module

public import MobilityMatters.Variants.Gathering.TwoColourSegment
public import MobilityMatters.Variants.Gathering.TwoColourSnapshot

@[expose] public section

/-!
# Algorithm 1 of Terai--Wada--Katayama under local awareness

Source: Terai2023Gathering, Algorithm 1 (PDF p. 15) and Lemmas 9--14 (PDF
pp. 17--20).  The paper's model is local-unaware, and under that model the
algorithm fails (`TwoColourCounterexample.lean`).  This file transcribes the
same rule table under **local awareness**: a robot sees the lights of every
robot, including the robots at its own position, so the colour supports it
reads are the global supports `support cfg A`, `support cfg B`.

The rule table reads the two endpoints of the longest-distance segment (LDS)
in some order.  In the native engine that order is a classical choice made in
the robot's own frame, so it is not a function of the global configuration.
The transcription therefore passes the ordered pair explicitly
(`ruleCoreLP`), and one round is a *relation* `IsAwareStep`: every active
robot uses some longest pair of the occupied positions.  The deterministic
rule `awareRule` (the classical choice in global coordinates) is one instance.

The convergence proof (separate modules) uses the invariant `Inv`, the
lexicographic measure `measure`, and the witness predicate `Witness` defined
here; the names of the phases follow the paper's colour-configurations:

| phase | definition | paper |
|---|---|---|
| all A, three or more positions | `support cfg B = ∅`, `3 ≤ (support cfg A).card` | AA*A, AAA (Lemma 9) |
| AA | `support cfg B = ∅`, `(support cfg A).card = 2` | AA (Lemma 10) |
| all B | `support cfg A = ∅` | BB*B, BBB (Lemma 12) |
| two A positions | `(support cfg A).card = 2`, `support cfg B ≠ ∅` | AB*A, ABA (Lemmas 11, 13) |
| one A position | `(support cfg A).card = 1`, `support cfg B ≠ ∅` | AB*B, BB*A (Lemma 14) |

| Source item | Lean declaration | Status |
|---|---|---|
| Algorithm 1 with explicit LDS endpoints | `ruleCoreLP`, `ruleCore_eq_ruleCoreLP` | DEFINED, agreement with `ruleCore` PROVED |
| local-aware rule on a global configuration | `awareRuleLP`, `awareRule` | DEFINED |
| one SSYNC non-rigid round, any endpoint order | `IsAwareStep`, `awareStep`, `awareStep_isAwareStep` | DEFINED, instance PROVED |
| the LDS and its midpoint | `ends`, `ldsLength`, `mid` | DEFINED |
| the invariant of the onLDS phases | `Inv` | DEFINED |
| the termination measure (Figure 3: `-δ`, `-2δ`, `#A decreases`) | `rank`, `countA`, `pending`, `cnt`, `total`, `measure` | DEFINED |
| the robot whose activation makes progress | `Witness` | DEFINED |
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane

variable {n : ℕ}

/-- The occupied positions of a configuration (the set `P(SS_i)` of the source,
which every robot sees in full). -/
noncomputable def seenSet (cfg : Config n) : Finset P :=
  Finset.univ.image fun j => (cfg j).1

/-- A point `x` is in `seenSet cfg` exactly when some robot `j` is at `x`. Used in `own_mem_seenSet`
and throughout the `TwoColourAware` phase proofs. -/
theorem mem_seenSet_iff (cfg : Config n) (x : P) :
    x ∈ seenSet cfg ↔ ∃ j, (cfg j).1 = x := by
  simp [seenSet]

/-- The position of every robot `i` is in `seenSet cfg`; so the set is nonempty as soon as there is a
robot, which is how `awareStep_isAwareStep` uses it. -/
theorem own_mem_seenSet (cfg : Config n) (i : Fin n) : (cfg i).1 ∈ seenSet cfg :=
  (mem_seenSet_iff cfg _).mpr ⟨i, rfl⟩

/-- Algorithm 1, lines 1--20, with the ordered pair `lp` of LDS endpoints given
explicitly: `lp.1`, `lp.2` play the roles of the endpoints, the nearest one to
the robot (`p_n` of the source) is chosen by comparing distances, with `lp.1`
on ties, and the midpoint is `(p_n + p_f)/2`.  Cardinalities count positions. -/
noncomputable def ruleCoreLP (own : P) (ownColour : Fin 2) (a b : Finset P) (lp : P × P) :
    Fin 2 × P :=
  if b = ∅ then
    if a.card = 1 then (ownColour, own)
    else if a.card = 2 then (B, Plane.midpoint lp.1 lp.2)
    else if own = (if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2) then (ownColour, own)
    else (ownColour, if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2)
  else if a = ∅ then
    (if own = (if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2) then A else ownColour, own)
  else if ownColour = A then
    if a.card = 1 then (ownColour, own)
    else if a = {lp.1, lp.2} ∧ b = {Plane.midpoint lp.1 lp.2} then
      (B, Plane.midpoint lp.1 lp.2)
    else (ownColour, own)
  else if a.card = 1 then (ownColour, onlyPoint a)
  else (ownColour, Plane.midpoint lp.1 lp.2)

/-- The classical rule `ruleCore` is the explicit rule at the classical choice
of ordered endpoints. -/
theorem ruleCore_eq_ruleCoreLP (own : P) (ownColour : Fin 2) (seen a b : Finset P) :
    ruleCore own ownColour seen a b = ruleCoreLP own ownColour a b (longestPair seen) := by
  rfl

/-- The local-aware rule of robot `i` in the global configuration, with the
ordered LDS endpoints `lp`: the colour supports are the full supports. -/
noncomputable def awareRuleLP (cfg : Config n) (i : Fin n) (lp : P × P) : Fin 2 × P :=
  ruleCoreLP (cfg i).1 (cfg i).2 (support cfg A) (support cfg B) lp

/-- The local-aware rule with the classical choice of ordered endpoints. -/
noncomputable def awareRule (cfg : Config n) (i : Fin n) : Fin 2 × P :=
  ruleCore (cfg i).1 (cfg i).2 (seenSet cfg) (support cfg A) (support cfg B)

/-- For every robot `i`, `awareRule cfg i` is the explicit rule `awareRuleLP` at the chosen longest
pair `longestPair (seenSet cfg)` of the occupied positions. Used in `awareStep_isAwareStep`. -/
theorem awareRule_eq (cfg : Config n) (i : Fin n) :
    awareRule cfg i = awareRuleLP cfg i (longestPair (seenSet cfg)) :=
  ruleCore_eq_ruleCoreLP _ _ _ _ _

/-- One SSYNC round of the local-aware program with the classical endpoint
choice and the actual non-rigid stopping rule. -/
noncomputable def awareStep (δ : ℝ) (active : Set (Fin n)) (τ : Fin n → ℝ)
    (cfg : Config n) : Config n := fun i =>
  if i ∈ active then
    let r := awareRule cfg i
    (stopPoint (cfg i).1 r.2 (τ i) δ, r.1)
  else cfg i

/-- One SSYNC round of Algorithm 1 under local awareness, with the ordered LDS
endpoints of every active robot chosen freely among the longest pairs of the
occupied positions (the native engine chooses them in the robot's frame), and
the actual non-rigid stopping rule with minimum move `δ` and travel `τ`. -/
structure IsAwareStep (δ : ℝ) (active : Set (Fin n)) (τ : Fin n → ℝ)
    (cfg cfg' : Config n) : Prop where
  act : ∀ i ∈ active, ∃ lp : P × P, IsLongestPair (seenSet cfg) lp ∧
    cfg' i = (stopPoint (cfg i).1 (awareRuleLP cfg i lp).2 (τ i) δ, (awareRuleLP cfg i lp).1)
  idle : ∀ i ∉ active, cfg' i = cfg i

/-- The deterministic round is one such round. -/
theorem awareStep_isAwareStep (δ : ℝ) (active : Set (Fin n)) (τ : Fin n → ℝ)
    (cfg : Config n) : IsAwareStep δ active τ cfg (awareStep δ active τ cfg) where
  act := fun i hi => ⟨longestPair (seenSet cfg),
    longestPair_spec _ ⟨_, own_mem_seenSet cfg i⟩, by
      simp only [awareStep, hi, ↓reduceIte, awareRule_eq]⟩
  idle := fun i hi => by simp only [awareStep, hi, ↓reduceIte]

/-! ## The LDS of a configuration -/

/-- The classical ordered longest pair of the occupied positions. -/
noncomputable def ends (cfg : Config n) : P × P := longestPair (seenSet cfg)

/-- The length `dis(C)` of the LDS. -/
noncomputable def ldsLength (cfg : Config n) : ℝ := dist (ends cfg).1 (ends cfg).2

/-- The midpoint of the LDS. -/
noncomputable def mid (cfg : Config n) : P := Plane.midpoint (ends cfg).1 (ends cfg).2

/-- All robots at one point. -/
def Gathered (cfg : Config n) : Prop := ∃ g, ∀ i, (cfg i).1 = g

/-- The invariant of the onLDS phases: every occupied position lies on the
segment of the longest pair, and in a mixed-colour configuration the A robots
sit at the endpoints only (the A robots move only while turning B, lines 4 and
14--16, or in an all-A configuration, line 7). -/
def Inv (cfg : Config n) : Prop :=
  (∀ x ∈ seenSet cfg, x ∈ segment ℝ (ends cfg).1 (ends cfg).2) ∧
  (support cfg B = ∅ ∨ support cfg A = ∅ ∨
    support cfg A ⊆ {(ends cfg).1, (ends cfg).2})

/-! ## The termination measure

Lexicographic in `(⌊dis/δ⌋, rank, #A robots, robots not at their target,
⌊total remaining distance/δ⌋)`.  The rank orders the phases along the
transition diagram of Figure 3: `5` all A with inner robots, `4` all B, `3`
AA, `2` two A positions, `1` one A position, `0` gathered.  An all-B
configuration arises only from AA or from two A positions by a round in which
the LDS shrinks by at least `2δ`, which pays for the rank going up from `4`
to `3` when it turns into AA. -/

/-- The phase rank. -/
noncomputable def rank (cfg : Config n) : ℕ :=
  if Gathered cfg then 0
  else if support cfg A = ∅ then 4
  else if support cfg B = ∅ then (if (support cfg A).card = 2 then 3 else 5)
  else if (support cfg A).card = 2 then 2
  else 1

/-- The number of A robots, counted only outside the goal (an all-B gathered
configuration turns A, which must not raise the measure). -/
noncomputable def countA (cfg : Config n) : ℕ :=
  if Gathered cfg then 0 else (Finset.univ.filter fun i => (cfg i).2 = A).card

/-- The distance robot `i` still has to travel to the target of the current
phase: its nearest endpoint (all A with inner robots), the midpoint (B robots
when there are two A positions), the A point (one A position); `0` in the
phases with no movement. -/
noncomputable def pending (cfg : Config n) (i : Fin n) : ℝ :=
  if support cfg B = ∅ then
    (if 3 ≤ (support cfg A).card then
      min (dist (cfg i).1 (ends cfg).1) (dist (cfg i).1 (ends cfg).2) else 0)
  else if support cfg A = ∅ then 0
  else if (support cfg A).card = 2 then
    (if (cfg i).2 = B then dist (cfg i).1 (mid cfg) else 0)
  else dist (cfg i).1 (onlyPoint (support cfg A))

/-- The robots not yet at their target. -/
noncomputable def cnt (cfg : Config n) : ℕ :=
  (Finset.univ.filter fun i => pending cfg i ≠ 0).card

/-- The total remaining distance. -/
noncomputable def total (cfg : Config n) : ℝ := ∑ i, pending cfg i

/-- The termination measure, in the lexicographic order on `ℕ⁵`. -/
noncomputable def measure (δ : ℝ) (cfg : Config n) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (⌊ldsLength cfg / δ⌋₊, toLex (rank cfg, toLex (countA cfg,
    toLex (cnt cfg, ⌊total cfg / δ⌋₊))))

/-- A robot whose activation strictly decreases the measure: an inner robot
(all A with inner robots), any robot (AA), a robot at an endpoint (all B), an
A robot when all B robots are at the midpoint and otherwise a B robot not at
the midpoint (two A positions), a robot not at the A point (one A position). -/
noncomputable def Witness (cfg : Config n) (i : Fin n) : Prop :=
  if Gathered cfg then False
  else if support cfg A = ∅ then
    (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2
  else if support cfg B = ∅ then
    (if (support cfg A).card = 2 then True
      else (cfg i).1 ≠ (ends cfg).1 ∧ (cfg i).1 ≠ (ends cfg).2)
  else if (support cfg A).card = 2 then
    (if support cfg B = {mid cfg} then (cfg i).2 = A
      else (cfg i).2 = B ∧ (cfg i).1 ≠ mid cfg)
  else (cfg i).1 ≠ onlyPoint (support cfg A)

instance : WellFoundedLT (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) := inferInstance

end MobilityMatters.Variants.Gathering.TwoColourProgram
