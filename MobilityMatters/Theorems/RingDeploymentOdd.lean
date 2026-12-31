module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.SuccPred.Nat

@[expose] public section

/-!
# Exact deployment on an unoriented ring: the median algorithm works when `n` is odd

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model,
with no bridge to a generated model.  Record: the open question
`ring-deployment/oriented/open/content-2644d65e37107a9594305990c26eaf5731b85354d9e535c7365913020d457514` ("which capabilities allow asynchronous exact
deployment on unoriented rings?"); the generated variant is the oriented ring with chirality, while
this file's model is the unoriented ring with semi-synchronous steps.  User:
`Survey/RingDeployment/Proofs.lean` reads `median_algorithm_deploys` as library content, "not in
the model of the variant".  Missing for a bridge: the ASYNC staleness, the frame independence and a
generated model of the unoriented ring.  Reachable (root import).

**Report.** `proof/ring-deployment-unknown-d.md` ("Uniform deployment on a ring: is knowing
`d` necessary, and what replaces orientation?"), Section 4.3.

**Theorem 5 of the report** (quoted):

> **Theorem 5.** For odd `n ≥ 3`, MED solves exact deployment on an unoriented ring with
> unlimited visibility, by oblivious robots under ASYNC with non-rigid moves, from every
> initial configuration of distinct points. This holds even if each robot's chirality and
> unit of length may change from cycle to cycle (variable frames). No collision occurs, the
> cyclic order of the robots never changes, and the final configuration is uniform and
> quiescent.

**Corollary 6 of the report** (quoted):

> **Corollary 6 (parity characterisation).** On an unoriented ring with unlimited
> visibility, oblivious robots, and either SSYNC or ASYNC (rigid or non-rigid moves):
> exact deployment of `n` robots is solvable from every initial configuration **if `n` is
> odd** (Theorem 5); it is not solvable from every initial configuration **if `n` is even**
> (the paper's Theorem 1).

This file formalises the **"if" half** of Corollary 6: the *median algorithm* `MED` of the
report, transcribed into Lean, and the proof of Theorem 5 **in the model of this file**:
the invariants (I1)-(I3), the attainment of the median, the progress lemma and the
termination step are all proved, and the main theorem `median_algorithm_deploys` has no
hypothesis beyond the model (odd `n ≥ 3`, `L > 0`, `δ₀ > 0`, an initial configuration of
distinct points written in cyclic order).  What the model of this file does **not**
capture, and so what of Theorem 5 is still not formalised, is listed under *Not
formalised* below: the ASYNC staleness (the model's steps are semi-synchronous: every
active robot looks at the current configuration) and the frame-independence lemma (the
rule is written in the global frame).  The "only if" half (Flocchini, Prencipe and
Santoro, Theorem 1) is **not** formalised here.

## The model

* The **ring** is the circle of circumference `L` (the ring of `MobilityMatters.Plane`:
  `AddCircle L`).  It carries `n` robots, which are points; they move along the ring.
* A configuration is written as a **lift to the line**: `x i` is the position of the robot
  with lift index `i : ℤ`.  The robot with index `i + n` is the robot with index `i`, `n`
  steps around the ring, and stands `L` further along the line.  The robots are therefore
  indexed by `ℤ` and the physical robot is the index modulo `n`.
* The robots are **oblivious** (no memory between cycles) and **anonymous**: the algorithm
  is the same for all of them.  They see the **whole ring** (unlimited visibility), so each
  robot knows the `n` gaps and the number of robots.
* **No common chirality.**  Each robot has its own orientation of the ring, and the
  adversary may change it (and the robot's unit of length) from cycle to cycle.  In the
  report the algorithm `MED` is computed in the robot's *own* frame, and the
  frame-independence lemma shows that every robot computes the same *physical* target.
  **In this file** the rule `Rule` is written directly in the global frame (the lift), so
  it *assumes* that lemma; the lemma itself is not formalised.
* The **scheduler** is the adversary's: at each step it chooses which robots perform a
  cycle, and how far each of them travels (the move is **non-rigid**: it may stop short of
  the target, but it covers at least `δ > 0` unless it reaches the target).  **In this
  file** every robot that performs a cycle in the step `t` looks at the configuration at
  the beginning of the step and all of them move during the step: the scheduler is
  **semi-synchronous** (SSYNC) with non-rigid moves.  The ASYNC staleness of the report
  (a robot acting on a snapshot taken before other robots moved) is **not** modelled.
* **Exact deployment** means that the `n` robots stand at the points `m + i·d`, where
  `d = L/n` is the distance between two neighbours: the gaps are all equal.  The
  configuration is then *quiescent*: no robot wants to move any more.

## The algorithm

The report re-parametrises a configuration by its **residues** `ρ_i = x_i - i·d`.  The
configuration is uniform exactly when all the residues are equal.  For an **odd** `n` the
**median** `m` of the residues is a single value, and it is the only choice that commutes
with the two operations the adversary may perform on the coordinates: translation (change
of the reference robot) and reflection (change of the chirality).  Hence every robot
computes the same target `τ_i = m + i·d`, and:

* if `δ_i = m - ρ_i` is zero, the robot stays where it is;
* otherwise the robot looks at the arc of length `|δ_i|` it has to travel, from itself
  towards `τ_i`, *including* `τ_i` and *excluding* the robot itself.  If that arc is free
  of robots the robot moves to `τ_i` (a non-rigid move may stop short); otherwise it
  stays.

## The proof, in outline

1. **The median.**  For a multiset of reals with an odd number of elements the median is
   the unique value with at least half of the elements below it and at least half above
   it (`IsMedian`); it is unique (`isMedian_unique`) and the median of a multiset of
   odd cardinality is one (`isMedian_medianOf`).
2. **The algorithm.**  `Rule` is the rule of the report, read on the configuration the
   robot looked at: the robot moves towards its target `τ_i = m + i·d`, by at most the
   distance to the target, and only if the arc it has to travel is free of robots; a
   non-null move either reaches the target or covers at least `δ₀` (the non-rigidity
   assumption A2 of [Flocchini2008Deployment]).  `rule_sign` and `rule_sign_at` are its
   immediate consequences (a robot that moves moves *towards* its target, and only when
   the arc is free), and `rule_moves`, `rule_moves_bwd` say that such a robot really
   moves.
3. **The invariants.**  `Inv1` is (I1): every robot moves monotonically towards its
   target and never passes it.  `Inv2` is (I2): the cyclic order of the robots never
   changes, so no two robots ever meet.  `invariants` proves (I1), (I2) and (I3) (the
   median of the residues, and hence the target of every robot, is the same at every
   time) by induction on the steps.
4. **Progress.**  `progress_free_path`: if some robot is not at its target, then some
   robot has a free path towards its target -- the chain of blocked robots of the report
   cannot run into the robot that is at its target.
5. **Attainment of the median.**  The median of the residues is one of the residues
   (`medianOf_mem`), so some robot stands on its target at time `0`
   (`median_attained`), and by (I1) it stays there (`placed_stays`).
6. **Termination.**  A move never increases the distance of a robot to its target, and a
   non-null move either ends on the target or decreases that distance by at least `δ₀`
   (`rule_progress`, `exec_progress`); a robot on its target does not move
   (`rule_at_target`, `exec_at_target`).  Hence every robot moves only finitely often
   (`robot_stops`), and since the robot with lift index `i` is the robot `i mod n`, from
   some time on no robot moves (`all_stop`).
7. **The theorem.**  `median_algorithm_deploys`: for every odd `n ≥ 3`, every fair
   execution of `MED` from a configuration of distinct points ends in the uniform
   configuration and stays there.  The static configuration reached by `all_stop` is
   uniform, since otherwise `progress_free_path` (fed by the placed robot) gives a robot
   with a free path, which by fairness performs a cycle and moves (`rule_moves`,
   `rule_moves_bwd`).
8. **Not formalised:** the ASYNC staleness (the model is SSYNC with non-rigid moves, see
   *The model*); the algorithm read on the robot's **own view**, that is the
   frame-independence lemma (whatever the chirality and the unit of the robot, it
   computes the same physical target); and the "only if" half of Corollary 6
   (Flocchini--Prencipe--Santoro, Theorem 1).

## Correspondence table

| human proof (report `proof/ring-deployment-unknown-d.md`) | Lean declaration | status |
|---|---|---|
| §4.3 "The median algorithm MED" (the rule of the robot) | `Rule`, `rule_sign`, `rule_sign_at`, `rule_moves`, `rule_moves_bwd` | proved |
| §4.3 "Residues" (`ρ_i = x_i - i·d`; uniform ⟺ all residues equal) | `residue`, `residues`, `target`, `tgtOf` | proved |
| §4.3 "the median is the unique residue value ..." | `IsMedian`, `isMedian_unique`, `isMedian_medianOf` | proved |
| §4.3 "(I1) each `x_i(t)` lies between `x_i(0)` and `τ_i`, and moves monotonically" | `Inv1`, `invariants` | proved |
| §4.3 "(I2) `x_i(t) < x_{i+1}(t)`: the cyclic order never changes" | `Inv2`, `invariants` | proved |
| §4.3 "(I3) every Look computes the same targets `τ_i`" | `invariants` | proved |
| §4.3 "the residues equal to `m` stay at `m`", "`m` is attained", "a placed robot exists, the one with residue `m`" | `medianOf_mem`, `median_attained`, `placed_stays` | proved |
| §4.3 "Progress: some robot that is not placed has a free path" | `progress_free_path` | proved |
| §4.3 "Termination": "every non-null move either covers at least `δ` or ends on the target" | `rule_progress`, `rule_at_target`, `exec_progress`, `exec_at_target`, `distTo_anti` | proved |
| §4.3 "Termination": "each robot makes finitely many non-null moves" | `robot_stops` | proved |
| §4.3 "Termination": "there is a time after which every robot is static" | `periodic_mul`, `all_stop` | proved |
| §4.3 "Termination": "suppose `C* ≠ T(C(0))` ... contradiction" | `median_algorithm_deploys` (`hstatic`) | proved |
| §4.3 "Theorem 5" | `median_algorithm_deploys` | proved in the model of this file (SSYNC, non-rigid moves, global frame); no extra hypothesis |
| §4.3 ASYNC (moves decided on stale snapshots) | — | not formalised (the model is SSYNC) |
| §4.3 the algorithm read on the robot's **own view** (the frame-independence lemma) | — | not formalised (the rule is written in the global frame) |
| §4.3 "Corollary 6", the "only if" half (Flocchini–Prencipe–Santoro, Thm 1) | — | not formalised |
-/

namespace MobilityMatters.Theorems.RingDeploymentOdd

/-! ## The model -/

variable {n : ℕ}

/-- The **distance between two neighbours** of a uniform deployment of `n` robots on the
ring of circumference `L`: `d = L/n`. -/
noncomputable def gap (L : ℝ) (n : ℕ) : ℝ := L / (n : ℝ)

/-- The **residue** of the robot with lift index `i`: `x i - i·d`.  The configuration is
uniform (all the gaps equal `d`) exactly when all the residues are equal. -/
noncomputable def residue (L : ℝ) (n : ℕ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  x i - (i : ℝ) * gap L n

/-- The **multiset of the residues** of the `n` robots of a configuration: the robot with
lift index `i`, for `0 ≤ i < n`. -/
noncomputable def residues (L : ℝ) (n : ℕ) (x : ℤ → ℝ) : Multiset ℝ :=
  (Multiset.range n).map fun i : ℕ => residue L n x (i : ℤ)

/-- The **target** of the robot with lift index `i` when the median of the residues is
`m`: the point `m + i·d` of the line.  The targets are the uniform configuration whose
median residue is `m`. -/
noncomputable def target (L : ℝ) (n : ℕ) (m : ℝ) (i : ℤ) : ℝ := m + (i : ℝ) * gap L n

/-- The **signed displacement** of the robot with lift index `i` towards its target:
`m - ρ_i`.  It is positive when the robot has to move forwards (in the direction of
increasing indices) and negative when it has to move backwards. -/
noncomputable def displacement (L : ℝ) (n : ℕ) (m : ℝ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  target L n m i - x i

/-! ## The median of a multiset of reals -/

/-- `m` is the **median** of the multiset `s` of reals when `s` has an odd number of
elements, at least half of them (rounded up) are `≤ m` and at least half are `≥ m`.  For
an odd number of elements this singles out exactly one value: the middle one.

The second count is written `¬ x < m` (that is `m ≤ x`) so that it is the complement of
the count of the elements `< m`; the two are then related by the cardinality of `s`. -/
def IsMedian (s : Multiset ℝ) (m : ℝ) : Prop :=
  Odd s.card ∧
    s.countP (fun x => x ≤ m) ≥ s.card / 2 + 1 ∧
    s.countP (fun x => ¬ x < m) ≥ s.card / 2 + 1

/-- The **median** of a multiset of reals: the element at rank `card / 2` in increasing
order (the middle one when the cardinality is odd). -/
noncomputable def medianOf (s : Multiset ℝ) : ℝ := (s.sort).getD (s.card / 2) 0

/-- Counting the elements of a multiset that satisfy a predicate is monotone in the
predicate. -/
theorem countP_mono {α : Type*} {s : Multiset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ a, p a → q a) : s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : p a
    · have h1 : Multiset.countP p (a ::ₘ s) = Multiset.countP p s + 1 :=
        Multiset.countP_cons_of_pos s ha
      have h2 : Multiset.countP q (a ::ₘ s) = Multiset.countP q s + 1 :=
        Multiset.countP_cons_of_pos s (h a ha)
      rw [h1, h2]
      omega
    · by_cases hqa : q a
      · have h1 : Multiset.countP p (a ::ₘ s) = Multiset.countP p s :=
          Multiset.countP_cons_of_neg s ha
        have h2 : Multiset.countP q (a ::ₘ s) = Multiset.countP q s + 1 :=
          Multiset.countP_cons_of_pos s hqa
        rw [h1, h2]
        omega
      · have h1 : Multiset.countP p (a ::ₘ s) = Multiset.countP p s :=
          Multiset.countP_cons_of_neg s ha
        have h2 : Multiset.countP q (a ::ₘ s) = Multiset.countP q s :=
          Multiset.countP_cons_of_neg s hqa
        rw [h1, h2]
        omega

/-- The count of a predicate over a multiset is the count over its sorted list. -/
theorem countP_sort {s : Multiset ℝ} (p : ℝ → Prop) [DecidablePred p] :
    s.countP p = (s.sort).countP (fun b => decide (p b)) := by
  have h1 : (↑(s.sort) : Multiset ℝ).countP p = List.countP (fun b => decide (p b)) (s.sort) :=
    Multiset.coe_countP p (s.sort)
  rw [Multiset.sort_eq] at h1
  exact h1

/-- In a sorted list, the number of elements that are `≤ l[k]` is at least `k+1`, and the
number of elements that are `< l[k]` is at most `k`. -/
theorem countP_sorted {l : List ℝ} (hp : l.Pairwise (· ≤ ·)) {k : ℕ} (hk : k < l.length) :
    l.countP (fun b => decide (b ≤ l[k])) ≥ k + 1 ∧
      l.countP (fun b => decide (b < l[k])) ≤ k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    have hpt : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    have hat : ∀ b ∈ t, a ≤ b := (List.pairwise_cons.mp hp).1
    cases k with
    | zero =>
      have hnot : ∀ b ∈ t, ¬ (decide (b < a) = true) := by
        intro b hb
        simpa only [decide_eq_true_eq] using not_lt_of_ge (hat b hb)
      simp only [List.getElem_cons_zero]
      rw [List.countP_cons, List.countP_cons]
      constructor
      · simp
      · rw [List.countP_eq_zero.2 hnot]
        simp
    | succ k =>
      have hk' : k < t.length := by simpa using hk
      have hmem : t[k] ∈ t := List.getElem_mem hk'
      have hat' : a ≤ t[k] := hat t[k] hmem
      have hdec : decide (a ≤ t[k]) = true := by simp [hat']
      simp only [List.getElem_cons_succ, List.countP_cons, hdec, if_true]
      obtain ⟨h1, h2⟩ := ih hpt hk'
      constructor
      · omega
      · by_cases hlt : decide (a < t[k]) = true
        · rw [if_pos hlt]
          omega
        · rw [if_neg hlt]
          omega

/-- The median of a multiset of reals with an odd number of elements is a median. -/
theorem isMedian_medianOf {s : Multiset ℝ} (hodd : Odd s.card) (hne : 0 < s.card) :
    IsMedian s (medianOf s) := by
  obtain ⟨k, hk⟩ := hodd
  have hodd' : Odd s.card := ⟨k, hk⟩
  have hcard : s.card = 2 * k + 1 := by omega
  have hsort : (s.sort).Pairwise (· ≤ ·) := Multiset.pairwise_sort s (r := (· ≤ ·))
  have hlen : (s.sort).length = s.card := by
    simpa using (Multiset.length_sort s (r := (· ≤ ·)))
  have hklt : k < (s.sort).length := by omega
  have hget : medianOf s = (s.sort)[k] := by
    have h1 : s.card / 2 = k := by omega
    unfold medianOf
    rw [h1]
    exact List.getD_eq_getElem (s.sort) 0 hklt
  have hmain := countP_sorted hsort hklt
  have hle : s.countP (fun x => x ≤ medianOf s) ≥ k + 1 := by
    rw [countP_sort]
    simpa only [hget] using hmain.1
  have hlt : s.countP (fun x => x < medianOf s) ≤ k := by
    rw [countP_sort]
    simpa only [hget] using hmain.2
  have hge : s.countP (fun x => ¬ x < medianOf s)
      = s.card - s.countP (fun x => x < medianOf s) := by
    have h := Multiset.card_eq_countP_add_countP (s := s) (p := fun x => x < medianOf s)
    omega
  refine ⟨hodd', ?_, ?_⟩
  · have h1 : s.card / 2 = k := by omega
    omega
  · have h1 : s.card / 2 = k := by omega
    omega

/-- The median of a multiset of reals with an odd number of elements is unique. -/
theorem isMedian_unique {s : Multiset ℝ} {m m' : ℝ} (hm : IsMedian s m) (hm' : IsMedian s m') :
    m = m' := by
  have key : ∀ a b : ℝ, a < b → IsMedian s a → IsMedian s b → False := by
    intro a b hab ⟨hodd, hle, hge⟩ ⟨_hodd', hle', hge'⟩
    have hcard : s.card = 2 * (s.card / 2) + 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have h1 : s.countP (fun x => ¬ x < b) ≤ s.countP (fun x => ¬ x ≤ a) :=
      countP_mono (fun x hx => by
        have h1 : b ≤ x := le_of_not_gt hx
        have h2 : a < x := lt_of_lt_of_le hab h1
        intro hc
        exact (lt_irrefl x) (lt_of_le_of_lt hc h2))
    have h2 : s.countP (fun x => ¬ x ≤ a) + s.countP (fun x => x ≤ a) = s.card := by
      have h := Multiset.card_eq_countP_add_countP (s := s) (p := fun x => x ≤ a)
      omega
    have h3 : s.countP (fun x => x ≤ a) ≥ s.card / 2 + 1 := hle
    have h4 : s.countP (fun x => ¬ x < b) ≥ s.card / 2 + 1 := hge'
    omega
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exact absurd hlt.ne (fun _ => key m m' hlt hm hm')
  · exact heq
  · exact absurd hgt.ne (fun _ => key m' m hgt hm' hm)

/-! ## The configuration, the rule and the execution -/

/-- A **configuration** of the `n` robots on the ring of circumference `L`, written as a
lift to the line: `x i` is the position of the robot with lift index `i`.  The robot
with index `i + n` is the robot with index `i`, `n` steps around the ring, and stands `L`
further along the line. -/
structure Conf (n : ℕ) (L : ℝ) where
  /-- the lifted position of the robot with lift index `i` -/
  x : ℤ → ℝ
  /-- the lift is periodic: `n` steps around the ring add one circumference -/
  per : ∀ i, x (i + n) = x i + L

/-- The **median of the residues** of a configuration: the point the robots are heading
for. -/
noncomputable def medOf (n : ℕ) (L : ℝ) (c : Conf n L) : ℝ := medianOf (residues L n c.x)

/-- The **target** of the robot with lift index `i` in the configuration `c`: the point
`m + i·d`, where `m` is the median of the residues of `c` and `d = L/n`. -/
noncomputable def tgtOf (n : ℕ) (L : ℝ) (c : Conf n L) (i : ℤ) : ℝ :=
  target L n (medOf n L c) i

/-- The **rule** of the median algorithm, for the robot with lift index `i` in the
configuration `c`, which moves by the signed amount `u`.

* If the robot already stands at its target, it stays (`u = 0`).
* If its target is ahead of it (the displacement `τ - x i` is positive), it may move
  forwards, but only by at most the distance to the target, and only if the arc it has
  to travel is free of robots: the arc of length `|δ|` from the robot towards its
  target, *including* the target and *excluding* the robot itself.  A non-null move
  either reaches the target or covers at least `δ₀` (the non-rigidity assumption A2 of
  [Flocchini2008Deployment]).
* If its target is behind it, symmetrically. -/
noncomputable def Rule (n : ℕ) (L : ℝ) (δ₀ : ℝ) (c : Conf n L) (i : ℤ) (u : ℝ) : Prop :=
  (tgtOf n L c i = c.x i ∧ u = 0) ∨
  (0 < tgtOf n L c i - c.x i ∧
    ((c.x (i + 1) > tgtOf n L c i ∧ 0 < u ∧ u ≤ tgtOf n L c i - c.x i ∧
        (u = tgtOf n L c i - c.x i ∨ δ₀ ≤ u)) ∨
     (c.x (i + 1) ≤ tgtOf n L c i ∧ u = 0))) ∨
  (tgtOf n L c i - c.x i < 0 ∧
    ((c.x (i - 1) < tgtOf n L c i ∧ tgtOf n L c i - c.x i ≤ u ∧ u < 0 ∧
        (u = tgtOf n L c i - c.x i ∨ δ₀ ≤ -u)) ∨
     (c.x (i - 1) ≥ tgtOf n L c i ∧ u = 0)))

/-- An **execution** of the median algorithm on the ring of circumference `L` with `n`
robots.

* `conf t` is the configuration at the beginning of the step `t`;
* the adversary chooses the robots that perform a cycle (`act`);
* a robot that performs a cycle looks at the configuration `conf t` at the beginning of
  the step and moves during the step (the steps are semi-synchronous; the ASYNC
  staleness of the report is not modelled);
* the move is `step t i`: the signed distance the robot travels.  It is `0` when the
  robot does not move;
* `fair` says every robot performs a cycle infinitely often. -/
structure Execution (n : ℕ) (L : ℝ) (δ₀ : ℝ) where
  /-- the configuration at each step -/
  conf : ℕ → Conf n L
  /-- the robots that perform a cycle in the step `t` -/
  act : ℕ → ℤ → Prop
  /-- the robot with index `i+n` is the robot with index `i` -/
  act_per : ∀ t i, act t (i + n) ↔ act t i
  /-- the signed distance the robot with lift index `i` travels in the step `t` -/
  step : ℕ → ℤ → ℝ
  /-- the periodicity of the displacement -/
  step_per : ∀ t i, step t (i + n) = step t i
  /-- a robot that does not perform a cycle does not move -/
  inact : ∀ t i, ¬ act t i → step t i = 0
  /-- the configurations evolve by the displacements -/
  evolve : ∀ t i, (conf (t + 1)).x i = (conf t).x i + step t i
  /-- the rule of the algorithm, on the configuration the robot looked at -/
  rule : ∀ t i, act t i → Rule n L δ₀ (conf t) i (step t i)
  /-- every robot performs a cycle infinitely often -/
  fair : ∀ i t, ∃ t' ≥ t, act t' i
  /-- the minimum distance a non-rigid move covers -/
  hδ : 0 < δ₀

/-! ## Small facts about the multiset of residues -/

/-- The multiset of the residues has as many elements as there are robots. -/
theorem residues_card (L : ℝ) (n : ℕ) (x : ℤ → ℝ) : (residues L n x).card = n := by
  simp [residues]

/-- The count of a predicate over the image of a multiset is the count over the
multiset. -/
theorem countP_map {α β : Type*} {s : Multiset α} {p : β → Prop} [DecidablePred p]
    (f : α → β) : (s.map f).countP p = s.countP (fun a => p (f a)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons]
    by_cases h : p (f a)
    · have h1 : Multiset.countP p (f a ::ₘ s.map f) = Multiset.countP p (s.map f) + 1 :=
        Multiset.countP_cons_of_pos (s.map f) h
      have h2 : Multiset.countP (fun a => p (f a)) (a ::ₘ s)
          = Multiset.countP (fun a => p (f a)) s + 1 :=
        Multiset.countP_cons_of_pos s h
      rw [h1, h2, ih]
    · have h1 : Multiset.countP p (f a ::ₘ s.map f) = Multiset.countP p (s.map f) :=
        Multiset.countP_cons_of_neg (s.map f) h
      have h2 : Multiset.countP (fun a => p (f a)) (a ::ₘ s)
          = Multiset.countP (fun a => p (f a)) s :=
        Multiset.countP_cons_of_neg s h
      rw [h1, h2, ih]

/-! ## The invariants of the execution -/

/-- The point `x` is **between** the points `a` and `b`. -/
def Between (a b x : ℝ) : Prop := min a b ≤ x ∧ x ≤ max a b

/-- Being between is transitive along the segment: if `x` is between `a` and `b`, and `y`
is between `x` and `b`, then `y` is between `a` and `b`. -/
theorem between_trans {a b x y : ℝ} (h1 : Between a b x) (h2 : Between x b y) :
    Between a b y := by
  rcases h1 with ⟨h1l, h1u⟩
  rcases h2 with ⟨h2l, h2u⟩
  unfold Between
  by_cases hab : a ≤ b
  · have hxb : x ≤ b := by rw [max_eq_right hab] at h1u; exact h1u
    have hmin : min x b = x := min_eq_left hxb
    have hmax : max x b = b := max_eq_right hxb
    have hax : a ≤ x := by rw [min_eq_left hab] at h1l; exact h1l
    have hxy : x ≤ y := by rw [hmin] at h2l; exact h2l
    have hyb : y ≤ b := by rw [hmax] at h2u; exact h2u
    rw [min_eq_left hab, max_eq_right hab]
    exact ⟨le_trans hax hxy, hyb⟩
  · have hba : b ≤ a := le_of_not_ge hab
    have hbx : b ≤ x := by rw [min_eq_right hba] at h1l; exact h1l
    have hxa : x ≤ a := by rw [max_eq_left hba] at h1u; exact h1u
    have hmin : min x b = b := min_eq_right hbx
    have hmax : max x b = x := max_eq_left hbx
    have hby : b ≤ y := by rw [hmin] at h2l; exact h2l
    have hyx : y ≤ x := by rw [hmax] at h2u; exact h2u
    rw [min_eq_right hba, max_eq_left hba]
    exact ⟨hby, le_trans hyx hxa⟩

/-- **(I1)** At every time the robot `i` stands between the point where it started and
its target, it moves monotonically towards that target, and it stands between the
target and where it was at any earlier time. -/
def Inv1 (e : Execution n L δ₀) (m : ℝ) (t : ℕ) : Prop :=
  (∀ i, Between ((e.conf 0).x i) (target L n m i) ((e.conf t).x i)) ∧
  (∀ s ≤ t, ∀ i, Between ((e.conf s).x i) (target L n m i) ((e.conf t).x i)) ∧
  (∀ i, ((e.conf t).x i ≤ target L n m i → (e.conf (t + 1)).x i ≥ (e.conf t).x i) ∧
    ((e.conf t).x i ≥ target L n m i → (e.conf (t + 1)).x i ≤ (e.conf t).x i))

/-- **(I2)** The cyclic order of the robots never changes: no two robots ever meet. -/
def Inv2 (e : Execution n L δ₀) (t : ℕ) : Prop :=
  ∀ i, (e.conf t).x i < (e.conf t).x (i + 1)

/-! ## The consequences of the rule -/

/-- **The sign of the displacement.**  A robot that performs a cycle moves towards its
target and never past it, and it only moves when the arc it has to travel is free of
robots: if it moves forwards the target is ahead of it and the successor is beyond the
target; if it moves backwards the target is behind it and the predecessor is beyond the
target. -/
theorem rule_sign {n : ℕ} {L : ℝ} {δ₀ : ℝ} {c : Conf n L} {i : ℤ} {u : ℝ} {m : ℝ}
    (hr : Rule n L δ₀ c i u) (hm : medOf n L c = m) :
    (u = 0) ∨
    (0 < target L n m i - c.x i ∧ 0 < u ∧ u ≤ target L n m i - c.x i ∧
      c.x (i + 1) > target L n m i) ∨
    (target L n m i - c.x i < 0 ∧ target L n m i - c.x i ≤ u ∧ u < 0 ∧
      c.x (i - 1) < target L n m i) := by
  simp only [Rule, tgtOf] at hr
  rw [hm] at hr
  rcases hr with h | h | h
  · exact Or.inl h.2
  · rcases h.2 with hfree | hblock
    · exact Or.inr (Or.inl ⟨h.1, hfree.2.1, hfree.2.2.1, hfree.1⟩)
    · exact Or.inl hblock.2
  · rcases h.2 with hfree | hblock
    · exact Or.inr (Or.inr ⟨h.1, hfree.2.1, hfree.2.2.1, hfree.1⟩)
    · exact Or.inl hblock.2

/-- **The sign of the displacement, in an execution.**  When the median of the residues
is the same at the snapshot and now -- which is the invariant (I3) -- a robot that
performs a cycle moves towards its target and never past it, and it only moves when the
arc is free. -/
theorem rule_sign_at {n : ℕ} {L : ℝ} {δ₀ : ℝ} (e : Execution n L δ₀) {m : ℝ}
    (t : ℕ) (i : ℤ) (hm : ∀ s ≤ t, medOf n L (e.conf s) = m) (ha : e.act t i) :
    (e.step t i = 0) ∨
    (0 < target L n m i - (e.conf t).x i ∧ 0 < e.step t i ∧
        e.step t i ≤ target L n m i - (e.conf t).x i ∧
        (e.conf t).x (i + 1) > target L n m i) ∨
    (target L n m i - (e.conf t).x i < 0 ∧
        target L n m i - (e.conf t).x i ≤ e.step t i ∧ e.step t i < 0 ∧
        (e.conf t).x (i - 1) < target L n m i) := by
  have hmed_s : medOf n L (e.conf t) = m := hm t le_rfl
  obtain h := rule_sign (e.rule t i ha) hmed_s
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)

/-! ## The invariants of the execution -/

/-- The target of the successor of the robot `i` is one gap further along. -/
lemma target_succ (L : ℝ) (n : ℕ) (m : ℝ) (i : ℤ) :
    target L n m (i + 1) = target L n m i + gap L n := by
  simp only [target, gap]
  push_cast
  ring

/-- The residue of the robot `i` is at most `m` exactly when the robot stands at or
before its target. -/
lemma residue_le_iff {L : ℝ} {n : ℕ} (x : ℤ → ℝ) (m : ℝ) (i : ℤ) :
    residue L n x i ≤ m ↔ x i ≤ target L n m i := by
  simp only [residue, target]
  generalize hc : (i : ℝ) = c
  constructor <;> intro h <;> linarith

/-- The count of the residues that satisfy a predicate, read over the robots. -/
theorem countRes_map {L : ℝ} {n : ℕ} (x : ℤ → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (residues L n x).countP p
      = (Multiset.range n).countP (fun v : ℕ => p (residue L n x (v : ℤ))) := by
  unfold residues
  rw [countP_map]

/-- A number strictly below both `a` and `b` is strictly below their minimum. -/
lemma lt_min' {a b c : ℝ} (h1 : c < a) (h2 : c < b) : c < min a b := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right (le_of_not_ge h)]; exact h2

/-- The maximum of two numbers both below `c` is below `c`. -/
lemma max_lt' {a b c : ℝ} (h1 : a < c) (h2 : b < c) : max a b < c := by
  by_cases h : a ≤ b
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left (le_of_not_ge h)]; exact h1

/-- The residue of the robot `i` is below `m` exactly when the robot stands before
its target. -/
lemma residue_lt_iff {L : ℝ} {n : ℕ} (x : ℤ → ℝ) (m : ℝ) (i : ℤ) :
    residue L n x i < m ↔ x i < target L n m i := by
  simp only [residue, target]
  generalize hc : (i : ℝ) = c
  constructor <;> intro h <;> linarith

/-- The residue of the robot `i` is above `m` exactly when the robot stands after its
target. -/
lemma residue_gt_iff {L : ℝ} {n : ℕ} (x : ℤ → ℝ) (m : ℝ) (i : ℤ) :
    m < residue L n x i ↔ target L n m i < x i := by
  simp only [residue, target]
  generalize hc : (i : ℝ) = c
  constructor <;> intro h <;> linarith

/-- The residue of the robot `i` is at least `m` exactly when the robot stands at or
after its target. -/
lemma residue_not_lt_iff {L : ℝ} {n : ℕ} (x : ℤ → ℝ) (m : ℝ) (i : ℤ) :
    ¬ residue L n x i < m ↔ target L n m i ≤ x i := by
  simp only [residue, target]
  generalize hc : (i : ℝ) = c
  constructor <;> intro h <;> linarith

/-- **The invariants (I1), (I2) and (I3).**  In every execution of the median algorithm
the robots keep their cyclic order, every robot moves monotonically towards its target
without passing it, and the median of the residues -- hence the target of every robot --
is the same at every time. -/
theorem invariants {n : ℕ} (hn : Odd n) {L : ℝ} (hL : 0 < L) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (e : Execution n L δ₀) (m : ℝ)
    (hm : IsMedian (residues L n (e.conf 0).x) m)
    (horder : ∀ i, (e.conf 0).x i < (e.conf 0).x (i + 1)) :
    ∀ t, Inv1 e m t ∧ Inv2 e t ∧ (∀ s ≤ t, medOf n L (e.conf s) = m) := by
  have hn0 : 0 < n := by obtain ⟨k, hk⟩ := hn; omega
  have hd : 0 < gap L n := div_pos hL (by exact_mod_cast hn0)
  have hmed0 : medOf n L (e.conf 0) = m := by
    have h1 : IsMedian (residues L n (e.conf 0).x) (medOf n L (e.conf 0)) := by
      refine isMedian_medianOf ?_ ?_
      · rw [residues_card]; exact hn
      · rw [residues_card]; exact hn0
    exact isMedian_unique h1 hm
  intro t
  induction t using Nat.rec with
  | zero =>
    have hm0 : ∀ s ≤ 0, medOf n L (e.conf s) = m := by
      intro s hs
      have : s = 0 := Nat.eq_zero_of_le_zero hs
      subst this
      exact hmed0
    have hsg : ∀ i, e.step 0 i = 0 ∨
        (0 < target L n m i - (e.conf 0).x i ∧ 0 < e.step 0 i ∧
          e.step 0 i ≤ target L n m i - (e.conf 0).x i ∧
          (e.conf 0).x (i + 1) > target L n m i) ∨
        (target L n m i - (e.conf 0).x i < 0 ∧
          target L n m i - (e.conf 0).x i ≤ e.step 0 i ∧ e.step 0 i < 0 ∧
          (e.conf 0).x (i - 1) < target L n m i) := by
      intro i
      by_cases ha : e.act 0 i
      · exact rule_sign_at e 0 i hm0 ha
      · exact Or.inl (e.inact 0 i ha)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · intro s hs i
      have : s = 0 := Nat.eq_zero_of_le_zero hs
      subst this
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · intro i
      constructor
      · intro h
        rcases hsg i with hs | hs | hs
        · rw [e.evolve 0 i, hs]; simp
        · rw [e.evolve 0 i]; linarith
        · exfalso; linarith [hs.1, h]
      · intro h
        rcases hsg i with hs | hs | hs
        · rw [e.evolve 0 i, hs]; simp
        · exfalso; linarith [hs.1, h]
        · rw [e.evolve 0 i]; linarith
    · exact horder
    · exact hm0
  | succ t ih =>
    obtain ⟨⟨h1a, h1c, h1b⟩, h2t, h3⟩ := ih
    have hstep : ∀ i, e.step t i = 0 ∨
        (0 < target L n m i - (e.conf t).x i ∧ 0 < e.step t i ∧
          e.step t i ≤ target L n m i - (e.conf t).x i ∧
          (e.conf t).x (i + 1) > target L n m i) ∨
        (target L n m i - (e.conf t).x i < 0 ∧
          target L n m i - (e.conf t).x i ≤ e.step t i ∧ e.step t i < 0 ∧
          (e.conf t).x (i - 1) < target L n m i) := by
      intro i
      by_cases ha : e.act t i
      · exact rule_sign_at e t i h3 ha
      · exact Or.inl (e.inact t i ha)
    have hsign : ∀ i, e.step t i = 0 ∨
        (0 < e.step t i ∧ 0 < target L n m i - (e.conf t).x i) ∨
        (e.step t i < 0 ∧ target L n m i - (e.conf t).x i < 0) := by
      intro i
      rcases hstep i with hs | hs | hs
      · exact Or.inl hs
      · exact Or.inr (Or.inl ⟨hs.2.1, hs.1⟩)
      · exact Or.inr (Or.inr ⟨hs.2.2.1, hs.1⟩)
    -- (I1) at time t+1: the robots stand between their starting point and their target
    have h1a' : ∀ i, Between ((e.conf 0).x i) (target L n m i) ((e.conf (t + 1)).x i) := by
      intro i
      rcases hstep i with hs | hs | hs
      · rw [e.evolve t i, hs]; simpa using h1a i
      · refine ⟨?_, ?_⟩
        · have h1 := h1a i
          rw [e.evolve t i]
          exact le_trans h1.1 (by linarith [hs.2.1])
        · have hle : (e.conf t).x i + e.step t i ≤ target L n m i := by linarith [hs.1, hs.2.2.1]
          rw [e.evolve t i]
          exact le_trans hle (le_max_right _ _)
      · refine ⟨?_, ?_⟩
        · have hle : target L n m i ≤ (e.conf t).x i + e.step t i := by linarith [hs.1, hs.2.1]
          rw [e.evolve t i]
          exact le_trans (min_le_right _ _) hle
        · have h1 := h1a i
          rw [e.evolve t i]
          exact le_trans (by linarith [hs.2.2.1]) h1.2
    -- the robot stands between its position at time t and its target
    have hmid : ∀ i, Between ((e.conf t).x i) (target L n m i) ((e.conf (t + 1)).x i) := by
      intro i
      rcases hstep i with hs | hs | hs
      · rw [e.evolve t i, hs]
        simp only [add_zero]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      · refine ⟨?_, ?_⟩
        · rw [e.evolve t i]
          exact le_trans (min_le_left _ _) (by linarith [hs.2.1])
        · have hle : (e.conf t).x i + e.step t i ≤ target L n m i := by linarith [hs.1, hs.2.2.1]
          rw [e.evolve t i]
          exact le_trans hle (le_max_right _ _)
      · refine ⟨?_, ?_⟩
        · have hle : target L n m i ≤ (e.conf t).x i + e.step t i := by linarith [hs.1, hs.2.1]
          rw [e.evolve t i]
          exact le_trans (min_le_right _ _) hle
        · rw [e.evolve t i]
          exact le_trans (by linarith [hs.2.2.1]) (le_max_left _ _)
    -- (I3) at time t+1: the median does not change
    have hmed : medOf n L (e.conf (t + 1)) = m := by
      have hism : IsMedian (residues L n (e.conf (t + 1)).x) m := by
        refine ⟨by rw [residues_card]; exact hn, ?_, ?_⟩
        · rw [countRes_map, residues_card]
          have hmono : (Multiset.range n).countP
                  (fun v : ℕ => (fun r => r ≤ m) (residue L n (e.conf 0).x (v : ℤ)))
                ≤ (Multiset.range n).countP
                  (fun v : ℕ => (fun r => r ≤ m) (residue L n (e.conf (t + 1)).x (v : ℤ))) := by
            refine countP_mono ?_
            intro v hv
            have hx0 : (e.conf 0).x (v : ℤ) ≤ target L n m (v : ℤ) := by
              have := (residue_le_iff (e.conf 0).x m (v : ℤ)).mp hv
              exact this
            have h1 := h1a' v
            have hmax : (e.conf (t + 1)).x (v : ℤ)
                ≤ max ((e.conf 0).x (v : ℤ)) (target L n m (v : ℤ)) := h1.2
            have hle : (e.conf (t + 1)).x (v : ℤ) ≤ target L n m (v : ℤ) := by
              rw [max_eq_right hx0] at hmax
              exact hmax
            exact (residue_le_iff (e.conf (t + 1)).x m (v : ℤ)).mpr hle
          have h0 : (Multiset.range n).countP
                  (fun v : ℕ => (fun r => r ≤ m) (residue L n (e.conf 0).x (v : ℤ))) ≥ n / 2 + 1 := by
            have hm2 := hm.2.1
            rw [residues_card] at hm2
            rw [countRes_map] at hm2
            exact hm2
          calc (Multiset.range n).countP
                  (fun v : ℕ => (fun r => r ≤ m) (residue L n (e.conf (t + 1)).x (v : ℤ)))
              ≥ (Multiset.range n).countP
                  (fun v : ℕ => (fun r => r ≤ m) (residue L n (e.conf 0).x (v : ℤ))) := hmono
            _ ≥ n / 2 + 1 := h0
        · rw [countRes_map, residues_card]
          have hmono : (Multiset.range n).countP
                  (fun v : ℕ => (fun r => ¬ r < m) (residue L n (e.conf 0).x (v : ℤ)))
                ≤ (Multiset.range n).countP
                  (fun v : ℕ => (fun r => ¬ r < m) (residue L n (e.conf (t + 1)).x (v : ℤ))) := by
            refine countP_mono ?_
            intro v hv
            have hx0 : target L n m (v : ℤ) ≤ (e.conf 0).x (v : ℤ) := by
              have h1 := (residue_not_lt_iff (e.conf 0).x m (v : ℤ)).mp hv
              exact h1
            have h1 := h1a' v
            have hmin : min ((e.conf 0).x (v : ℤ)) (target L n m (v : ℤ))
                ≤ (e.conf (t + 1)).x (v : ℤ) := h1.1
            have hle : target L n m (v : ℤ) ≤ (e.conf (t + 1)).x (v : ℤ) := by
              rw [min_eq_right hx0] at hmin
              exact hmin
            have h1' : ¬ residue L n (e.conf (t + 1)).x (v : ℤ) < m := by
              intro h2
              have hx : (e.conf (t + 1)).x (v : ℤ) < target L n m (v : ℤ) :=
                (residue_lt_iff (e.conf (t + 1)).x m (v : ℤ)).mp h2
              linarith
            exact h1'
          have h0 : (Multiset.range n).countP
                  (fun v : ℕ => (fun r => ¬ r < m) (residue L n (e.conf 0).x (v : ℤ))) ≥ n / 2 + 1 := by
            have hm2 := hm.2.2
            rw [residues_card] at hm2
            rw [countRes_map] at hm2
            exact hm2
          calc (Multiset.range n).countP
                  (fun v : ℕ => (fun r => ¬ r < m) (residue L n (e.conf (t + 1)).x (v : ℤ)))
              ≥ (Multiset.range n).countP
                  (fun v : ℕ => (fun r => ¬ r < m) (residue L n (e.conf 0).x (v : ℤ))) := hmono
            _ ≥ n / 2 + 1 := h0
      have h1 : IsMedian (residues L n (e.conf (t + 1)).x) (medOf n L (e.conf (t + 1))) := by
        refine isMedian_medianOf ?_ ?_
        · rw [residues_card]; exact hn
        · rw [residues_card]; exact hn0
      exact isMedian_unique h1 hism
    -- (I1) at time t+1: the robot stands between any earlier position and its target
    have h1c' : ∀ s ≤ t + 1, ∀ i, Between ((e.conf s).x i) (target L n m i) ((e.conf (t + 1)).x i) :=
      by
        intro s hs i
        by_cases hst : s = t + 1
        · subst hst
          exact ⟨min_le_left _ _, le_max_left _ _⟩
        · have hle : s ≤ t := by omega
          exact between_trans (h1c s hle i) (hmid i)
    -- (I2) at time t+1: the cyclic order is preserved
    have h2' : ∀ i, (e.conf (t + 1)).x i < (e.conf (t + 1)).x (i + 1) := by
      intro i
      by_cases hf : 0 < e.step t i
      · -- the robot i moves forwards: it does not pass its target, and the robot i+1
        -- is beyond that target
        rcases hstep i with hs | hs | hs
        · exact absurd hf (by linarith [hs])
        · have hgt : (e.conf t).x (i + 1) > target L n m i := hs.2.2.2
          have hmid' := hmid (i + 1)
          have hlow : min ((e.conf t).x (i + 1)) (target L n m (i + 1))
              ≤ (e.conf (t + 1)).x (i + 1) := hmid'.1
          have hgt2 : (e.conf (t + 1)).x (i + 1) > target L n m i := by
            have h2 := target_succ L n m i
            have h3 : target L n m i < target L n m (i + 1) := by rw [h2]; linarith
            have h4 : target L n m i
                < min ((e.conf t).x (i + 1)) (target L n m (i + 1)) := lt_min' hgt h3
            linarith
          have hle : (e.conf (t + 1)).x i ≤ target L n m i := by
            have h2 := hs.2.2.1
            rw [e.evolve t i]
            linarith
          linarith
        · exact absurd hf (by linarith [hs.2.2.1])
      · by_cases hb : e.step t (i + 1) < 0
        · -- the robot i+1 moves backwards: it does not pass its target, and the robot i
          -- is before that target
          rcases hstep (i + 1) with hs | hs | hs
          · exact absurd hb (by linarith [hs])
          · exact absurd hb (by linarith [hs.2.1])
          · have hlt : (e.conf t).x i < target L n m (i + 1) := by
              simpa using hs.2.2.2
            have hmid' := hmid i
            have hupp : (e.conf (t + 1)).x i ≤ max ((e.conf t).x i) (target L n m i) := hmid'.2
            have hlt2 : (e.conf (t + 1)).x i < target L n m (i + 1) := by
              have h2 := target_succ L n m i
              have h3 : target L n m i < target L n m (i + 1) := by rw [h2]; linarith
              have h4 : max ((e.conf t).x i) (target L n m i) < target L n m (i + 1) :=
                max_lt' hlt h3
              linarith
            have hge : target L n m (i + 1) ≤ (e.conf (t + 1)).x (i + 1) := by
              have h2 := hs.2.1
              rw [e.evolve t (i + 1)]
              linarith
            linarith
        · -- neither moves towards the other: the gap does not shrink
          have hui : e.step t i ≤ 0 := by
            rcases hsign i with hs | hs | hs
            · simp [hs]
            · exact absurd hf (by simp [hs.1])
            · exact le_of_lt hs.1
          have hvi : 0 ≤ e.step t (i + 1) := by
            rcases hsign (i + 1) with hs | hs | hs
            · simp [hs]
            · exact le_of_lt hs.1
            · exact absurd hs.1 hb
          rw [e.evolve t i, e.evolve t (i + 1)]
          linarith [h2t i]
    -- (I1) at time t+1: the robots move monotonically towards their target
    have h1b' : ∀ i, ((e.conf (t + 1)).x i ≤ target L n m i → (e.conf (t + 2)).x i ≥ (e.conf (t + 1)).x i) ∧
        ((e.conf (t + 1)).x i ≥ target L n m i → (e.conf (t + 1)).x i ≥ (e.conf (t + 2)).x i) := by
      intro i
      have hsg : e.step (t + 1) i = 0 ∨
          (0 < target L n m i - (e.conf (t + 1)).x i ∧ 0 < e.step (t + 1) i ∧
            e.step (t + 1) i ≤ target L n m i - (e.conf (t + 1)).x i ∧
            (e.conf (t + 1)).x (i + 1) > target L n m i) ∨
          (target L n m i - (e.conf (t + 1)).x i < 0 ∧
            target L n m i - (e.conf (t + 1)).x i ≤ e.step (t + 1) i ∧ e.step (t + 1) i < 0 ∧
            (e.conf (t + 1)).x (i - 1) < target L n m i) := by
        by_cases ha : e.act (t + 1) i
        · exact rule_sign_at e (t + 1) i (fun s hs => by
            by_cases hst : s = t + 1
            · subst hst; exact hmed
            · exact h3 s (by omega)) ha
        · exact Or.inl (e.inact (t + 1) i ha)
      constructor
      · intro h
        rcases hsg with hs | hs | hs
        · rw [e.evolve (t + 1) i, hs]; simp
        · rw [e.evolve (t + 1) i]; linarith
        · exfalso; linarith [hs.1, h]
      · intro h
        rcases hsg with hs | hs | hs
        · rw [e.evolve (t + 1) i, hs]; simp
        · exfalso; linarith [hs.1, h]
        · rw [e.evolve (t + 1) i]; linarith
    refine ⟨⟨h1a', h1c', h1b'⟩, h2', ?_⟩
    intro s hs
    by_cases hst : s = t + 1
    · subst hst; exact hmed
    · exact h3 s (by omega)

/-- A robot that performs a cycle, whose target is ahead of it and whose arc to the
target is free, moves: the rule of the median algorithm does not let it stay. -/
theorem rule_moves {n : ℕ} {L : ℝ} {δ₀ : ℝ} {c : Conf n L} {i : ℤ} {u : ℝ} {m : ℝ}
    (hr : Rule n L δ₀ c i u) (hm : medOf n L c = m)
    (hf : 0 < target L n m i - c.x i) (hfree : target L n m i < c.x (i + 1)) : u ≠ 0 := by
  rcases hr with h | h | h
  · exfalso
    have h1 := h.1
    simp only [tgtOf, hm] at h1
    linarith
  · rcases h.2 with hfree' | hblock
    · exact ne_of_gt hfree'.2.1
    · exfalso
      have h1 := hblock.1
      simp only [tgtOf, hm] at h1
      linarith
  · exfalso
    have h1 := h.1
    simp only [tgtOf, hm] at h1
    linarith

/-- A robot that performs a cycle, whose target is behind it and whose arc to the
target is free, moves: the rule of the median algorithm does not let it stay. -/
theorem rule_moves_bwd {n : ℕ} {L : ℝ} {δ₀ : ℝ} {c : Conf n L} {i : ℤ} {u : ℝ} {m : ℝ}
    (hr : Rule n L δ₀ c i u) (hm : medOf n L c = m)
    (hf : target L n m i - c.x i < 0) (hfree : c.x (i - 1) < target L n m i) : u ≠ 0 := by
  rcases hr with h | h | h
  · exfalso
    have h1 := h.1
    simp only [tgtOf, hm] at h1
    linarith
  · exfalso
    have h1 := h.1
    simp only [tgtOf, hm] at h1
    linarith
  · rcases h.2 with hfree' | hblock
    · exact ne_of_lt hfree'.2.2.1
    · exfalso
      have h1 := hblock.1
      simp only [tgtOf, hm] at h1
      linarith

/-! ## Progress -/

/-- The robot `i` is **forward**: its target is ahead of it. -/
def forward (L : ℝ) (n : ℕ) (m : ℝ) (x : ℤ → ℝ) (i : ℤ) : Prop := 0 < target L n m i - x i

/-- The robot `i` is **backward**: its target is behind it. -/
def backward (L : ℝ) (n : ℕ) (m : ℝ) (x : ℤ → ℝ) (i : ℤ) : Prop := target L n m i < x i

/-- The arc the robot `i` has to travel forwards is free of robots: the next robot is
beyond the target. -/
def freeFwd (L : ℝ) (n : ℕ) (m : ℝ) (x : ℤ → ℝ) (i : ℤ) : Prop := target L n m i < x (i + 1)

/-- The arc the robot `i` has to travel backwards is free of robots: the previous robot
is beyond the target. -/
def freeBwd (L : ℝ) (n : ℕ) (m : ℝ) (x : ℤ → ℝ) (i : ℤ) : Prop := x (i - 1) < target L n m i

/-- **The propagation.**  A blocked forward robot is followed by a forward robot which is
not at its target: the chain of the report. -/
lemma forward_blocked {n : ℕ} {L : ℝ} (hd : 0 < gap L n) {m : ℝ} {x : ℤ → ℝ} {i : ℤ}
    (hb : ¬ freeFwd L n m x i) :
    forward L n m x (i + 1) ∧ x (i + 1) ≠ target L n m (i + 1) := by
  have h1 : x (i + 1) ≤ target L n m i := by
    have h := hb
    simp only [freeFwd, not_lt] at h
    linarith
  have h2 : target L n m i < target L n m (i + 1) := by
    rw [target_succ L n m i]; linarith
  refine ⟨?_, ?_⟩
  · rw [forward]; linarith
  · linarith

/-- **The propagation, backwards.** -/
lemma backward_blocked {n : ℕ} {L : ℝ} (hd : 0 < gap L n) {m : ℝ} {x : ℤ → ℝ} {i : ℤ}
    (hb : ¬ freeBwd L n m x i) :
    backward L n m x (i - 1) ∧ x (i - 1) ≠ target L n m (i - 1) := by
  have h1 : target L n m i ≤ x (i - 1) := by
    have h := hb
    simp only [freeBwd, not_lt] at h
    linarith
  have h2 : target L n m (i - 1) < target L n m i := by
    have h := target_succ L n m (i - 1)
    rw [show (i - 1 + 1 : ℤ) = i by omega] at h
    linarith
  refine ⟨?_, ?_⟩
  · rw [backward]; linarith
  · linarith

/-- The lifted positions repeat every `n` steps, with a shift of one circumference. -/
lemma x_add_n {n : ℕ} {L : ℝ} {x : ℤ → ℝ} (hper : ∀ i, x (i + n) = x i + L)
    (i : ℤ) (q : ℕ) : x (i + (q : ℤ) * n) = x i + (q : ℝ) * L := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : i + ((q + 1 : ℕ) : ℤ) * n = (i + (q : ℤ) * n) + n := by
      push_cast
      ring
    rw [h1, hper, ih]
    push_cast
    ring

/-- The residues repeat every `n` steps. -/
lemma residue_add_n {n : ℕ} (hn : 0 < n) {L : ℝ} {x : ℤ → ℝ}
    (hper : ∀ i, x (i + n) = x i + L)
    (i : ℤ) (q : ℕ) : residue L n x (i + (q : ℤ) * n) = residue L n x i := by
  have hnd : (n : ℝ) * gap L n = L := by
    simp only [gap]
    have hne : (n : ℝ) ≠ 0 := by
      have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : (0 : ℕ) < n)
      exact ne_of_gt h1
    field_simp
  rw [residue, residue, x_add_n hper i q]
  push_cast
  nlinarith [hnd]

/-- The lifted positions repeat every `n` steps, backwards. -/
lemma x_sub_n {n : ℕ} {L : ℝ} {x : ℤ → ℝ} (hper : ∀ i, x (i + n) = x i + L)
    (i : ℤ) (q : ℕ) : x (i - (q : ℤ) * n) = x i - (q : ℝ) * L := by
  have hx : ∀ (j : ℤ), x (j - n) = x j - L := by
    intro j
    have h1 := hper (j - n)
    have h2 : (j - n) + n = j := by omega
    rw [h2] at h1
    linarith
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : i - ((q + 1 : ℕ) : ℤ) * n = (i - (q : ℤ) * n) - n := by push_cast; ring
    rw [h1, hx, ih]
    push_cast
    ring

/-- The residues repeat every `n` steps, backwards. -/
lemma residue_sub_n {n : ℕ} (hn : 0 < n) {L : ℝ} {x : ℤ → ℝ}
    (hper : ∀ i, x (i + n) = x i + L)
    (i : ℤ) (q : ℕ) : residue L n x (i - (q : ℤ) * n) = residue L n x i := by
  have hnd : (n : ℝ) * gap L n = L := by
    simp only [gap]
    have hne : (n : ℝ) ≠ 0 := by
      have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : (0 : ℕ) < n)
      exact ne_of_gt h1
    field_simp
  rw [residue, residue, x_sub_n hper i q]
  push_cast
  nlinarith [hnd]

/-- **Progress.**  If some robot is not at its target, then some robot has a free path
towards its target: the chain of blocked robots of the report cannot run into the robot
that is at its target. -/
theorem progress_free_path {n : ℕ} {L : ℝ} (hd : 0 < gap L n) {m : ℝ} (x : ℤ → ℝ)
    (hper : ∀ i, x (i + n) = x i + L)
    (hplaced : ∃ p : ℤ, 0 ≤ p ∧ p < n ∧ x p = target L n m p)
    (hnone : ∃ i, x i ≠ target L n m i) :
    ∃ i, (forward L n m x i ∧ freeFwd L n m x i) ∨
      (backward L n m x i ∧ freeBwd L n m x i) := by
  by_cases hnf : ∃ i, (forward L n m x i ∧ freeFwd L n m x i) ∨
      (backward L n m x i ∧ freeBwd L n m x i)
  · exact hnf
  · obtain ⟨i, hi⟩ := hnone
    push_neg at hnf
    obtain ⟨p, hp0, hp1, hpx⟩ := hplaced
    have hres_p : residue L n x p = m := by
      rw [residue]
      have hpx' : x p = m + (p : ℝ) * gap L n := by simpa only [target] using hpx
      linarith [hpx']
    have hqn : ∀ q : ℕ, ((q : ℕ) : ℤ) * n ≥ (q : ℤ) := by
      intro q
      have h1 : (q : ℕ) * n ≥ q := by
        have := Nat.mul_le_mul_left q (by omega : (1 : ℕ) ≤ n)
        simpa using this
      exact_mod_cast h1
    obtain ⟨q, hq⟩ : ∃ q : ℕ, p + ((q : ℕ) : ℤ) * n > i := by
      refine ⟨i.natAbs + 1, ?_⟩
      have h1 : ((i.natAbs + 1 : ℕ) : ℤ) * n ≥ ((i.natAbs + 1 : ℕ) : ℤ) := hqn _
      have h2 : ((i.natAbs + 1 : ℕ) : ℤ) > i := by
        have h3 : (i : ℤ) ≤ (i.natAbs : ℤ) := Int.le_natAbs
        have h4 : ((i.natAbs + 1 : ℕ) : ℤ) = (i.natAbs : ℤ) + 1 := by push_cast; omega
        omega
      omega
    by_cases hf : forward L n m x i
    · -- the forward chain
      have hri : residue L n x i < m := by
        rw [residue_lt_iff]
        have h2 := hf
        simp only [forward] at h2
        linarith
      have chain : ∀ k : ℕ, residue L n x (i + k) < m := by
        intro k
        induction k with
        | zero => simpa using hri
        | succ k ih =>
          have hfwd : forward L n m x (i + k) := by
            have h2 : x (i + k) < target L n m (i + k) := (residue_lt_iff x m (i + k)).mp ih
            simp only [forward]
            linarith
          have h1 := hnf (i + k)
          have h2 : ¬ freeFwd L n m x (i + k) := h1.1 hfwd
          have hblk : x (i + (k + 1)) ≤ target L n m (i + k) := by
            have h4 : x (i + k + 1) ≤ target L n m (i + k) := by
              simpa only [freeFwd, not_lt] using h2
            have h5 : i + k + 1 = i + (k + 1) := by ring
            rw [h5] at h4
            exact h4
          rw [residue_lt_iff]
          have h3 : target L n m (i + k) < target L n m (i + (k + 1)) := by
            have h := target_succ L n m (i + k)
            have h6 : (i + k) + 1 = i + (k + 1) := by ring
            rw [h6] at h
            linarith
          exact lt_of_le_of_lt hblk h3
      have h1 : i + ((p + ((q : ℕ) : ℤ) * n - i).toNat : ℤ) = p + ((q : ℕ) : ℤ) * n := by
        have h2 : (0 : ℤ) ≤ p + ((q : ℕ) : ℤ) * n - i := by omega
        rw [Int.toNat_of_nonneg h2]
        ring
      have h2 := chain (p + ((q : ℕ) : ℤ) * n - i).toNat
      rw [h1, residue_add_n (by omega : (0 : ℕ) < n) hper p q] at h2
      linarith [hres_p]
    · -- the backward chain
      have hri : m < residue L n x i := by
        have h2 : target L n m i < x i := by
          have h3 := hf
          simp only [forward] at h3
          have h3' : target L n m i - x i ≤ 0 := le_of_not_gt h3
          have h4 : target L n m i ≤ x i := by linarith
          exact lt_of_le_of_ne h4 (Ne.symm hi)
        exact (residue_gt_iff x m i).mpr h2
      have chain : ∀ k : ℕ, m < residue L n x (i - k) := by
        intro k
        induction k with
        | zero => simpa using hri
        | succ k ih =>
          have hbwd : backward L n m x (i - k) := by
            have h2 : target L n m (i - k) < x (i - k) := (residue_gt_iff x m (i - k)).mp ih
            simp only [backward]
            exact h2
          have h1 := hnf (i - k)
          have h2 : ¬ freeBwd L n m x (i - k) := h1.2 hbwd
          have hblk : target L n m (i - k) ≤ x (i - (k + 1)) := by
            have h4 : target L n m (i - k) ≤ x (i - k - 1) := by
              simpa only [freeBwd, not_lt] using h2
            have h5 : i - k - 1 = i - (k + 1) := by ring
            rw [h5] at h4
            exact h4
          have h3 : target L n m (i - (k + 1)) < target L n m (i - k) := by
            have h := target_succ L n m (i - (k + 1))
            have h6 : (i - (k + 1)) + 1 = i - k := by ring
            rw [h6] at h
            linarith
          have h4 : m < residue L n x (i - (k + 1)) := by
            rw [residue_gt_iff]
            linarith
          exact h4
      obtain ⟨q', hq'⟩ : ∃ q : ℕ, ((q : ℕ) : ℤ) * n ≥ p - i := by
        refine ⟨(p - i).natAbs + 1, ?_⟩
        have h1 : ((p - i).natAbs + 1 : ℕ) * n ≥ (p - i).natAbs + 1 := by
          have h2 := Nat.mul_le_mul_left ((p - i).natAbs + 1) (by omega : (1 : ℕ) ≤ n)
          simpa using h2
        have h3 : (((p - i).natAbs + 1 : ℕ) : ℤ) * n ≥ (((p - i).natAbs + 1 : ℕ) : ℤ) := by
          exact_mod_cast h1
        have h4 : (((p - i).natAbs + 1 : ℕ) : ℤ) ≥ p - i := by
          have h5 : (p - i).natAbs ≥ p - i := Int.le_natAbs
          have h6 : (((p - i).natAbs + 1 : ℕ) : ℤ) = (p - i).natAbs + 1 := by
            push_cast
            omega
          linarith
        omega
      have h1 : i - ((i - p + ((q' : ℕ) : ℤ) * n).toNat : ℤ) = p - ((q' : ℕ) : ℤ) * n := by
        have h2 : (0 : ℤ) ≤ i - p + ((q' : ℕ) : ℤ) * n := by
          have h3 : p - i ≤ ((q' : ℕ) : ℤ) * n := hq'
          linarith
        rw [Int.toNat_of_nonneg h2]
        ring
      have h2 := chain (i - p + ((q' : ℕ) : ℤ) * n).toNat
      rw [h1, residue_sub_n (by omega : (0 : ℕ) < n) hper p q'] at h2
      linarith [hres_p]

/-! ## Attainment of the median -/

/-- The median of a nonempty multiset of reals is one of its elements: it is the element
at rank `card / 2` of the sorted list. -/
theorem medianOf_mem {s : Multiset ℝ} (hne : 0 < s.card) : medianOf s ∈ s := by
  have hlen : (s.sort).length = s.card := by
    simpa using (Multiset.length_sort s (r := (· ≤ ·)))
  have hlt : s.card / 2 < (s.sort).length := by rw [hlen]; omega
  unfold medianOf
  rw [List.getD_eq_getElem _ 0 hlt]
  exact (Multiset.mem_sort _).mp (List.getElem_mem hlt)

/-- **The median is attained** (report §4.3: "`m` is one of the residues, so the robot
whose residue is `m` is already placed").  Some robot among the `n` robots has the median
of the residues as its residue, that is, it stands on its target. -/
theorem median_attained {n : ℕ} (hn : 0 < n) {L : ℝ} (x : ℤ → ℝ) :
    ∃ v : Fin n, x (v : ℤ) = target L n (medianOf (residues L n x)) (v : ℤ) := by
  have hmem : medianOf (residues L n x) ∈ residues L n x :=
    medianOf_mem (by rw [residues_card]; exact hn)
  obtain ⟨v, hv, hve⟩ := Multiset.mem_map.mp hmem
  refine ⟨⟨v, Multiset.mem_range.mp hv⟩, ?_⟩
  simp only [target]
  rw [← hve, residue]
  ring

/-- **A placed robot stays placed** (by (I1)): a robot that stands on its target at time
`0` stands on it at every time. -/
theorem placed_stays {n : ℕ} {L δ₀ : ℝ} (e : Execution n L δ₀) (m : ℝ)
    (hinv : ∀ t, Inv1 e m t) (i : ℤ) (h0 : (e.conf 0).x i = target L n m i) :
    ∀ t, (e.conf t).x i = target L n m i := by
  intro t
  have h := (hinv t).1 i
  rw [h0] at h
  obtain ⟨h1, h2⟩ := h
  simp only [min_self, max_self] at h1 h2
  linarith

/-! ## Termination -/

/-- **One step of the rule, measured by the distance to the target.**  A move never
increases the distance of the robot to its target, and a non-null move either brings
the robot onto its target or decreases that distance by at least `δ₀` (the
non-rigidity assumption A2 of [Flocchini2008Deployment]). -/
theorem rule_progress {n : ℕ} {L δ₀ : ℝ} {c : Conf n L} {i : ℤ} {u m : ℝ}
    (hr : Rule n L δ₀ c i u) (hm : medOf n L c = m) :
    |target L n m i - (c.x i + u)| ≤ |target L n m i - c.x i| ∧
    (u = 0 ∨ target L n m i - (c.x i + u) = 0 ∨
      |target L n m i - (c.x i + u)| ≤ |target L n m i - c.x i| - δ₀) := by
  simp only [Rule, tgtOf] at hr
  rw [hm] at hr
  rcases hr with ⟨_, h2⟩ | ⟨h1, ⟨_, h3, h4, h5⟩ | ⟨_, h3⟩⟩ |
      ⟨h1, ⟨_, h3, h4, h5⟩ | ⟨_, h3⟩⟩
  · subst h2; simp
  · refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (by linarith), abs_of_pos h1]; linarith
    · rcases h5 with h5 | h5
      · right; left; linarith
      · right; right; rw [abs_of_nonneg (by linarith), abs_of_pos h1]; linarith
  · subst h3; simp
  · refine ⟨?_, ?_⟩
    · rw [abs_of_nonpos (by linarith), abs_of_neg h1]; linarith
    · rcases h5 with h5 | h5
      · right; left; linarith
      · right; right; rw [abs_of_nonpos (by linarith), abs_of_neg h1]; linarith
  · subst h3; simp

/-- A robot that stands on its target does not move. -/
theorem rule_at_target {n : ℕ} {L δ₀ : ℝ} {c : Conf n L} {i : ℤ} {u m : ℝ}
    (hr : Rule n L δ₀ c i u) (hm : medOf n L c = m) (h : c.x i = target L n m i) :
    u = 0 := by
  simp only [Rule, tgtOf] at hr
  rw [hm] at hr
  rcases hr with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h2
  · exfalso; linarith
  · exfalso; linarith

/-- The **distance** of the robot `i` to its target `m + i·d` at time `t`. -/
noncomputable def distTo {n : ℕ} {L δ₀ : ℝ} (e : Execution n L δ₀) (m : ℝ) (i : ℤ)
    (t : ℕ) : ℝ :=
  |target L n m i - (e.conf t).x i|

/-- **One step of an execution, measured by the distance to the target**: the distance
never increases, and a step in which the robot moves either ends on the target or
decreases the distance by at least `δ₀`. -/
theorem exec_progress {n : ℕ} {L δ₀ : ℝ} (e : Execution n L δ₀) {m : ℝ}
    (hI3 : ∀ t, medOf n L (e.conf t) = m) (t : ℕ) (i : ℤ) :
    distTo e m i (t + 1) ≤ distTo e m i t ∧
    (e.step t i = 0 ∨ distTo e m i (t + 1) = 0 ∨
      distTo e m i (t + 1) ≤ distTo e m i t - δ₀) := by
  unfold distTo
  rw [e.evolve t i]
  by_cases ha : e.act t i
  · obtain ⟨h1, h2⟩ := rule_progress (e.rule t i ha) (hI3 t)
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact Or.inl h2
    · right; left; rw [h2]; simp
    · exact Or.inr (Or.inr h2)
  · rw [e.inact t i ha]
    simp

/-- A robot at distance `0` from its target does not move. -/
theorem exec_at_target {n : ℕ} {L δ₀ : ℝ} (e : Execution n L δ₀) {m : ℝ}
    (hI3 : ∀ t, medOf n L (e.conf t) = m) (t : ℕ) (i : ℤ) (h : distTo e m i t = 0) :
    e.step t i = 0 := by
  by_cases ha : e.act t i
  · refine rule_at_target (e.rule t i ha) (hI3 t) ?_
    have h1 : target L n m i - (e.conf t).x i = 0 := abs_eq_zero.mp h
    linarith
  · exact e.inact t i ha

/-- The distance to the target is non-increasing in time. -/
theorem distTo_anti {n : ℕ} {L δ₀ : ℝ} (e : Execution n L δ₀) {m : ℝ}
    (hI3 : ∀ t, medOf n L (e.conf t) = m) (i : ℤ) {s t : ℕ} (hst : s ≤ t) :
    distTo e m i t ≤ distTo e m i s := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact le_trans (exec_progress e hI3 t i).1 ih

/-- **Termination of one robot** (report §4.3, "Termination"): every robot makes only
finitely many non-null moves, since each of them either ends on the target (after which
the robot never moves again) or covers at least `δ₀` of the bounded distance to the
target.  So from some time on the robot does not move. -/
theorem robot_stops {n : ℕ} {L δ₀ : ℝ} (e : Execution n L δ₀) {m : ℝ}
    (hI3 : ∀ t, medOf n L (e.conf t) = m) (i : ℤ) :
    ∃ T, ∀ t ≥ T, e.step t i = 0 := by
  by_contra hcon
  push_neg at hcon
  -- the robot never reaches its target
  have hpos : ∀ t, 0 < distTo e m i t := by
    intro t
    rcases (abs_nonneg _ : (0 : ℝ) ≤ distTo e m i t).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨t', ht', hne⟩ := hcon t
      have h0 : distTo e m i t' = 0 :=
        le_antisymm (by rw [h]; exact distTo_anti e hI3 i ht') (abs_nonneg _)
      exact hne (exec_at_target e hI3 t' i h0)
  -- so every move covers at least `δ₀`
  have hdec : ∀ k : ℕ, ∃ T, distTo e m i T ≤ distTo e m i 0 - (k : ℝ) * δ₀ := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨t, ht, hne⟩ := hcon T
      refine ⟨t + 1, ?_⟩
      have hmono := distTo_anti e hI3 i ht
      rcases (exec_progress e hI3 t i).2 with h | h | h
      · exact absurd h hne
      · exact absurd h (ne_of_gt (hpos (t + 1)))
      · push_cast
        linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (distTo e m i 0 / δ₀)
  have hk' : distTo e m i 0 < (k : ℝ) * δ₀ := by
    rwa [div_lt_iff₀ e.hδ] at hk
  obtain ⟨T, hT⟩ := hdec k
  linarith [hpos T]

/-- A function on the lift indices that is periodic of period `n` is periodic of period
any multiple of `n`. -/
lemma periodic_mul {n : ℕ} (f : ℤ → ℝ) (hf : ∀ i, f (i + n) = f i) (j q : ℤ) :
    f (j + n * q) = f j := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show j + (n : ℤ) * (q + 1) = (j + n * q) + n by ring, hf, ih]
  | pred q ih =>
    have h := hf (j + n * (-(q : ℤ) - 1))
    rw [show j + (n : ℤ) * (-(q : ℤ) - 1) + n = j + n * (-(q : ℤ)) by ring, ih] at h
    exact h.symm

/-- **Termination** (report §4.3): from some time on no robot moves.  The `n` robots
stop one by one (`robot_stops`); the robot with lift index `i` is the robot `i mod n`. -/
theorem all_stop {n : ℕ} (hn : 0 < n) {L δ₀ : ℝ} (e : Execution n L δ₀) {m : ℝ}
    (hI3 : ∀ t, medOf n L (e.conf t) = m) :
    ∃ T, ∀ t ≥ T, ∀ i, e.step t i = 0 := by
  choose T hT using fun v : Fin n => robot_stops e hI3 (v : ℤ)
  refine ⟨Finset.univ.sup T, ?_⟩
  intro t ht i
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i (ne_of_gt hn')
  have h1 : i % (n : ℤ) < n := Int.emod_lt_of_pos i hn'
  have hi : e.step t i = e.step t (i % (n : ℤ)) := by
    have h := periodic_mul (e.step t) (e.step_per t) (i % (n : ℤ)) (i / (n : ℤ))
    rw [show i % (n : ℤ) + n * (i / (n : ℤ)) = i by
      rw [mul_comm]; exact Int.emod_add_ediv_mul i n] at h
    exact h
  let v : Fin n := ⟨(i % (n : ℤ)).toNat, by omega⟩
  have hv : ((v : ℕ) : ℤ) = i % (n : ℤ) := by
    simp only [v]
    exact Int.toNat_of_nonneg h0
  rw [hi, ← hv]
  exact hT v t (le_trans (Finset.le_sup (Finset.mem_univ v)) ht)

/-- **Theorem 5 (the "if" half of Corollary 6).**  Let `n ≥ 3` be odd and let `e` be a
fair execution of the median algorithm on the ring of circumference `L`, starting from a
configuration whose robots stand in cyclic order (distinct points).  Then the execution
ends in the **uniform configuration**: from some time on, every robot stands at its
target, so the gaps between the robots are all `d = L/n`, and the configuration is
quiescent (no robot wants to move any more).

The proof is the report's: the median is attained (`median_attained`, `placed_stays`),
the robots stop (`all_stop`, from the `δ₀`-assumption), and the static configuration is
uniform by the progress lemma and fairness.  The statement is in the model of this file:
SSYNC steps with non-rigid moves, the rule written in the global frame (see the module
docstring for what that leaves out of the report's Theorem 5). -/
theorem median_algorithm_deploys {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {L : ℝ} (hL : 0 < L)
    {δ₀ : ℝ} (hδ : 0 < δ₀) (e : Execution n L δ₀)
    (horder : ∀ i, (e.conf 0).x i < (e.conf 0).x (i + 1)) :
    ∃ T, ∀ t ≥ T, ∀ v : Fin n,
      (e.conf t).x (v : ℤ) = target L n (medOf n L (e.conf 0)) (v : ℤ) := by
  set m : ℝ := medOf n L (e.conf 0) with hmdef
  have hm : IsMedian (residues L n (e.conf 0).x) m := by
    have h1 : IsMedian (residues L n (e.conf 0).x) (medOf n L (e.conf 0)) := by
      refine isMedian_medianOf ?_ ?_
      · rw [residues_card]; exact hn
      · rw [residues_card]; exact by omega
    simpa only [hmdef] using h1
  have hinv := invariants hn hL hδ e m hm horder
  have hd : 0 < gap L n := div_pos hL (by exact_mod_cast (by omega : (0 : ℕ) < n))
  have hI3 : ∀ t, medOf n L (e.conf t) = m := fun t => (hinv t).2.2 t le_rfl
  -- termination: from some time `T₀` on no robot moves
  obtain ⟨T₀, hT₀⟩ := all_stop (by omega) e hI3
  -- attainment of the median: some robot stands on its target at every time
  have hplaced : ∀ t, ∃ v : Fin n, (e.conf t).x (v : ℤ) = target L n m (v : ℤ) := by
    obtain ⟨v, hv⟩ := median_attained (n := n) (L := L) (by omega) (e.conf 0).x
    exact fun t => ⟨v, placed_stays e m (fun t => (hinv t).1) (v : ℤ) hv t⟩
  -- the configuration does not change any more from `T₀` on
  have hconst : ∀ t, T₀ ≤ t → ∀ i, (e.conf t).x i = (e.conf T₀).x i := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht i
      by_cases h0 : t = T₀
      · subst h0; rfl
      · have h1 : T₀ ≤ t - 1 := by omega
        have h2 : (e.conf t).x i = (e.conf (t - 1)).x i := by
          have h3 := e.evolve (t - 1) i
          rw [show (t - 1 + 1 : ℕ) = t by omega] at h3
          rw [h3, hT₀ (t - 1) h1 i]
          simp
        rw [h2]
        exact ih (t - 1) (by omega) (by omega) i
  -- at the static configuration every robot stands at its target
  have hstatic : ∀ i, (e.conf T₀).x i = target L n m i := by
    by_contra hne
    push_neg at hne
    obtain ⟨i, hie⟩ := hne
    obtain ⟨r, hr⟩ : ∃ r, (forward L n m (e.conf T₀).x r ∧ freeFwd L n m (e.conf T₀).x r) ∨
        (backward L n m (e.conf T₀).x r ∧ freeBwd L n m (e.conf T₀).x r) := by
      refine progress_free_path hd (e.conf T₀).x (e.conf T₀).per ?_ ?_
      · obtain ⟨v, hv⟩ := hplaced T₀
        refine ⟨(v : ℤ), by omega, by omega, ?_⟩
        simpa only [hmdef] using hv
      · exact ⟨i, hie⟩
    -- the robot `r` performs a cycle after `T₀`, and then it must move
    obtain ⟨t, ht, hact⟩ := e.fair r T₀
    have hmedt : medOf n L (e.conf t) = m := by
      have h5 := (hinv t).2.2 t le_rfl
      simpa only [hmdef] using h5
    have hconf : (e.conf t).x = (e.conf T₀).x := by
      funext i
      exact hconst t ht i
    have hstep : e.step t r ≠ 0 := by
      rcases hr with hr | hr
      · have h1 : 0 < target L n m r - (e.conf T₀).x r := by simpa only [forward] using hr.1
        have h2 : target L n m r < (e.conf T₀).x (r + 1) := by simpa only [freeFwd] using hr.2
        rw [← hconf] at h1 h2
        exact rule_moves (e.rule t r hact) hmedt h1 h2
      · have h1' : target L n m r < (e.conf T₀).x r := by simpa only [backward] using hr.1
        have h1 : target L n m r - (e.conf T₀).x r < 0 := by linarith
        have h2 : (e.conf T₀).x (r - 1) < target L n m r := by simpa only [freeBwd] using hr.2
        rw [← hconf] at h1 h2
        exact rule_moves_bwd (e.rule t r hact) hmedt h1 h2
    -- but nothing moves after `T₀`
    rw [hT₀ t ht r] at hstep
    exact (hstep rfl).elim
  -- the configuration is the uniform one from `T₀` on
  refine ⟨T₀, ?_⟩
  intro t ht v
  rw [hconst t ht (v : ℤ)]
  exact hstatic (v : ℤ)

end MobilityMatters.Theorems.RingDeploymentOdd
