module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Variant `gathering/no-multiplicity` (Haiku lane): Prencipe's impossibility

Source: Prencipe, *On the feasibility of gathering by autonomous mobile robots*,
SIROCCO 2005 (LNCS 3499, pp. 246-261), journal version Theor. Comput. Sci. 384 (2007) 222-231
(the journal version was not read; the conference version was read). Survey data:
`problems/gathering.json`, variant `no-multiplicity` (SSYNC and ASYNC, unlimited visibility,
no multiplicity detection, no common coordinate system, `n >= 2`).

## Model formalised here

* Positions are the points of an additive commutative group `V` (the plane `R^2` is an
  instance; the proof only uses the group structure). Robots are `Fin (m+3)`, that is `n = m+3 >= 3`
  (the paper's `n >= 3`), and robot `0` is the **white** robot `r_n` of the paper; the others are
  **black**.
* Frames (the scenario of the proof, Assum1-3): black robots use the global frame, the white
  robot has both axes reversed, i.e. its local vector of a global vector `x` is `-x`
  (`fr`).
* View (no multiplicity detection, unlimited visibility, oblivious): the *set* of local
  positions of all robots, the robot itself included at the origin (`view`). Co-located robots
  are indistinguishable from one robot.
* Algorithm: a deterministic oblivious `A : Finset V -> V` giving a local displacement
  (`dest`, global destination `p i + fr i (A (view p i))`).
* Atom (SSYNC) activation: an arbitrary set of active robots each step, active robots move
  atomically to their destinations computed from the same configuration (`step`).
* Gathering: all robots at one point (`Gathered`). Fairness: every robot is active infinitely
  often (`Fair`).
* Schedules: the schedule of Lemma 5 is a deterministic machine on a control state `k`
  (`sched`, `nextK`, `cfg`); it is adaptive to the configuration, as the paper's schedules are.

## Status table

| source (paper, number, page) | Lean name | status |
|---|---|---|
| Lemma 1, p. 251 (black robots on one point see one view, so they move together) | `black_colocated_same_dest` | PROVED |
| Lemma 2, p. 251 (a blocked subset still follows the others) | — | STATED ONLY (not needed for Lemma 5) |
| Lemma 3, p. 253 (a stalled E-configuration never changes) | — | STATED ONLY (its use is inside Lemma 6) |
| Lemma 5, pp. 255-257 (no deterministic oblivious algorithm gathers from an E1-configuration, `n >= 3`) | `e1_fair_never_gathers` | PROVED for the schedule of the paper's Schedule 2 (control states `0..5`): from every E1-configuration the run is fair and never gathers; the case analysis of the paper is done in `dest_E1`, `midA_white`, `midB_last`, `midA_of_coll`, `fam_succ` |
| Lemma 4, p. 254 (`BuildE` reaches an E1- or E2-configuration from a valid start) | — | STATED ONLY, BLOCKED (see below) |
| Lemma 6, pp. 257-259 (no algorithm gathers from an E2-configuration) | — | STATED ONLY, BLOCKED (see below) |
| Theorem 2, p. 260 (no deterministic oblivious algorithm gathers from valid starts, `n >= 2`, Atom and Corda) | — | STATED ONLY: its reduction to Lemma 5 needs Lemmas 4 and 6 |

**Non-vacuity.** `e1_fair_never_gathers` is a statement that no algorithm gathers from E1 under
fair schedules. I did not exhibit an algorithm that does gather from E1 in this model, so there is
no witness that the goal is attainable in the same model; the lemma is not discharged as a
non-vacuous bound. The headline is not proved either (below), so no non-vacuity witness is claimed.

**BLOCKED: Lemma 4 and Lemma 6 (E2).** Lemma 4 reaches an E1-configuration when the white robot is
not on the gathering point of the first all-active gathering step. Otherwise it reaches an
E2-configuration: the white robot together with `n-2` black robots, and one black robot alone.
(Definition 2 of the paper states the sizes of the two groups the other way round; the proof of
Lemma 6 uses the reading given here.) Lemma 6 then assumes that the algorithm gathers from this
E2-configuration. The hypothesis of the theorem only gives gathering from valid (pairwise distinct)
starts, and an E2-configuration is not valid. I did not find a fair non-gathering continuation
from E2 that the hypothesis forces, so the chain valid start -> E1 is not closed here, and the
headline is not proved in this module.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(d) superseded** by `Variants/Gathering/NoMultiplicity.lean` and its bridge
`Survey/Gathering/Bridge.lean`, which discharge
`gathering/no-multiplicity/lower_bound/Prencipe2007Impossibility`
(`Claims.gathering.obligation_lb_Prencipe2007Impossibility_no_multiplicity_0`). This module proves only
Lemma 5 and leaves the headline unproved; no library module uses it, and it is reachable only from the
root `MobilityMatters.lean`.
-/

namespace MobilityMatters.Variants.Gathering.NoMultiplicityHaiku

open Finset

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- The white robot is robot `0`; its frame reverses both axes. -/
def fr {m : ℕ} (i : Fin (m + 3)) (x : V) : V := if i = 0 then -x else x

/-- The last robot, a black robot; the robot used as the "lone" black robot of the proof. -/
def lastR (m : ℕ) : Fin (m + 3) := ⟨m + 2, by omega⟩

/-- The set of local positions seen by robot `i` (itself included at `0`), without
multiplicities. -/
def view {m : ℕ} (p : Fin (m + 3) → V) (i : Fin (m + 3)) : Finset V :=
  univ.image (fun j => fr i (p j - p i))

/-- Global destination of robot `i` under the oblivious algorithm `A`. -/
def dest {m : ℕ} (A : Finset V → V) (p : Fin (m + 3) → V) (i : Fin (m + 3)) : V :=
  p i + fr i (A (view p i))

/-- Atomic step: the robots in `S` move to their destinations, the others stay. -/
def step {m : ℕ} (A : Finset V → V) (p : Fin (m + 3) → V) (S : Finset (Fin (m + 3))) :
    Fin (m + 3) → V :=
  fun i => if i ∈ S then dest A p i else p i

/-- Gathering: all robots on one point. -/
def Gathered {m : ℕ} (p : Fin (m + 3) → V) : Prop := ∀ i j, p i = p j

/-- Fairness: every robot is activated infinitely often. -/
def Fair {m : ℕ} (σ : ℕ → Finset (Fin (m + 3))) : Prop :=
  ∀ i : Fin (m + 3), ∀ t : ℕ, ∃ s ≥ t, i ∈ σ s

/-- Black robots: all robots but the white one. -/
def blk (m : ℕ) : Finset (Fin (m + 3)) := univ.erase 0

/-- The black robots except the lone one (`r_1..r_{n-2}` of the paper). -/
def subB (m : ℕ) : Finset (Fin (m + 3)) := (univ.erase 0).erase (lastR m)

/-- E1-configuration: the white robot alone on one point, all black robots on another. -/
def E1 {m : ℕ} (p : Fin (m + 3) → V) : Prop :=
  p 0 ≠ p 1 ∧ ∀ i, i ≠ 0 → p i = p 1

/-- Control state `k` of the schedule of Lemma 5 (paper's Schedule 2):
`0` = RuleB1 (black group moves), `1` = RuleW1 (white moves), `2,3` = RuleB2.2/2.3 after
the black group met the white robot, `4,5` = RuleW2.2/2.3. -/
def sched {m : ℕ} (A : Finset V → V) : (Fin (m + 3) → V) × ℕ → Finset (Fin (m + 3))
  | (p, k) =>
    if k = 0 then (if dest A p 1 = p 0 then subB m else blk m)
    else if k = 1 then (if dest A p 0 = p 1 then subB m else {0})
    else if k = 2 ∨ k = 4 then {0}
    else if k = 3 ∨ k = 5 then {lastR m}
    else ∅

/-- Next control state. -/
def nextK {m : ℕ} (A : Finset V → V) : (Fin (m + 3) → V) × ℕ → ℕ
  | (p, k) =>
    if k = 0 then (if dest A p 1 = p 0 then 2 else 1)
    else if k = 1 then (if dest A p 0 = p 1 then 4 else 0)
    else if k = 2 then 3
    else if k = 3 then 1
    else if k = 4 then 5
    else 0

/-- The run of the schedule of Lemma 5 from `p0`: configuration and control state. -/
def cfg {m : ℕ} (A : Finset V → V) (p0 : Fin (m + 3) → V) : ℕ → (Fin (m + 3) → V) × ℕ
  | 0 => (p0, 0)
  | t + 1 => (step A (cfg A p0 t).1 (sched A (cfg A p0 t)), nextK A (cfg A p0 t))

/-- The activation schedule of the run. -/
def schedule {m : ℕ} (A : Finset V → V) (p0 : Fin (m + 3) → V) (t : ℕ) :
    Finset (Fin (m + 3)) :=
  sched A (cfg A p0 t)

lemma fr_of_ne {m : ℕ} {i : Fin (m + 3)} (hi : i ≠ 0) (x : V) : fr i x = x := by
  simp [fr, hi]

lemma fr_zero {m : ℕ} (x : V) : fr (0 : Fin (m + 3)) x = -x := by
  simp [fr]

lemma view_pair {m : ℕ} {p : Fin (m + 3) → V} {i : Fin (m + 3)} {x : V}
    (h : ∀ j, fr i (p j - p i) = 0 ∨ fr i (p j - p i) = x)
    (hx : ∃ j, fr i (p j - p i) = x) : view p i = {0, x} := by
  obtain ⟨j, hj⟩ := hx
  ext y
  simp only [view, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    rcases h k with h' | h' <;> simp [h']
  · rintro (rfl | rfl)
    · exact ⟨i, by simp [fr]⟩
    · exact ⟨j, hj⟩


lemma one_ne_zero' {m : ℕ} : (1 : Fin (m + 3)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

lemma lastR_ne_zero {m : ℕ} : lastR m ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [lastR] at this

lemma lastR_ne_one {m : ℕ} : lastR m ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp [lastR] at this

lemma mem_subB {m : ℕ} (i : Fin (m + 3)) : i ∈ subB m ↔ i ≠ 0 ∧ i ≠ lastR m := by
  simp [subB, mem_erase]
  tauto

lemma mem_blk {m : ℕ} (i : Fin (m + 3)) : i ∈ blk m ↔ i ≠ 0 := by
  simp [blk]

lemma step_of_mem {m : ℕ} {A : Finset V → V} {p : Fin (m + 3) → V} {S : Finset (Fin (m + 3))}
    {i : Fin (m + 3)} (h : i ∈ S) : step A p S i = dest A p i := by
  simp [step, h]

lemma step_of_not_mem {m : ℕ} {A : Finset V → V} {p : Fin (m + 3) → V}
    {S : Finset (Fin (m + 3))} {i : Fin (m + 3)} (h : i ∉ S) : step A p S i = p i := by
  simp [step, h]

/-- Lemma 1 (paper p. 251): black robots on one point have the same view, hence move together. -/
lemma black_colocated_same_dest {m : ℕ} (A : Finset V → V) (p : Fin (m + 3) → V)
    {i j : Fin (m + 3)} (hi : i ≠ 0) (hj : j ≠ 0) (h : p i = p j) :
    dest A p i = dest A p j := by
  have hv : view p i = view p j := by
    simp only [view, fr_of_ne hi, fr_of_ne hj, h]
  unfold dest
  rw [hv, fr_of_ne hi, fr_of_ne hj, h]

/-- The destinations and views in an E1-configuration: the black robots and the white robot
see the same two-point view `{0, p 0 - p 1}`. -/
lemma dest_E1 {m : ℕ} (A : Finset V → V) {p : Fin (m + 3) → V} (h : E1 p) :
    (∀ i, i ≠ 0 → dest A p i = p 1 + A {0, p 0 - p 1}) ∧
      dest A p 0 = p 0 - A {0, p 0 - p 1} := by
  obtain ⟨hne, hB⟩ := h
  have hview0 : view p 0 = {0, p 0 - p 1} := by
    apply view_pair
    · intro j
      rw [fr_zero]
      by_cases hj : j = 0
      · subst hj; left; simp
      · right; rw [hB j hj, neg_sub]
    · exact ⟨1, by simp [fr_zero, neg_sub]⟩
  constructor
  · intro i hi
    have hview : view p i = {0, p 0 - p 1} := by
      apply view_pair
      · intro j
        rw [fr_of_ne hi, hB i hi]
        by_cases hj : j = 0
        · subst hj; right; rfl
        · left; rw [hB j hj, sub_self]
      · exact ⟨0, by rw [fr_of_ne hi, hB i hi]⟩
    unfold dest
    rw [hview, fr_of_ne hi, hB i hi]
  · unfold dest
    rw [hview0, fr_zero]
    exact (sub_eq_add_neg _ _).symm

def MidA {m : ℕ} (A : Finset V → V) (p : Fin (m + 3) → V) : Prop :=
  p 0 = p 1 ∧ p (lastR m) ≠ p 0 ∧ (∀ i, i ≠ 0 → i ≠ lastR m → p i = p 1) ∧
    A {0, p 0 - p (lastR m)} = p 0 - p (lastR m)

def MidB {m : ℕ} (A : Finset V → V) (p : Fin (m + 3) → V) : Prop :=
  p 0 = p (lastR m) ∧ p 1 ≠ p 0 ∧ (∀ i, i ≠ 0 → i ≠ lastR m → p i = p 1) ∧
    A {0, p 1 - p (lastR m)} = p 1 - p (lastR m)

/-- The white robot of a MidA-configuration moves onto the lone black robot (paper RuleB2.2). -/
lemma midA_white {m : ℕ} (A : Finset V → V) {p : Fin (m + 3) → V} (hM : MidA A p) :
    MidB A (step A p {0}) := by
  obtain ⟨h01, hlast, hsub, hA⟩ := hM
  have hview : view p 0 = {0, p 0 - p (lastR m)} := by
    apply view_pair
    · intro j
      rw [fr_zero]
      by_cases hj0 : j = 0
      · subst hj0; left; simp
      · by_cases hjl : j = lastR m
        · right; rw [hjl, neg_sub]
        · left; rw [hsub j hj0 hjl, ← h01, sub_self, neg_zero]
    · exact ⟨lastR m, by rw [fr_zero, neg_sub]⟩
  have hd0 : dest A p 0 = p (lastR m) := by
    unfold dest
    rw [hview, hA, fr_zero, neg_sub, add_sub_cancel]
  have hs0 : step A p {0} 0 = p (lastR m) := by
    rw [step_of_mem (by simp), hd0]
  have hsi : ∀ i, i ≠ 0 → step A p {0} i = p i := fun i hi =>
    step_of_not_mem (by simpa using hi)
  have h1 : step A p {0} 1 = p 1 := hsi 1 one_ne_zero'
  have hl : step A p {0} (lastR m) = p (lastR m) := hsi _ lastR_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs0, hl]
  · rw [h1, hs0]
    intro h
    apply hlast
    rw [h01]
    exact h.symm
  · intro i hi0 hil
    rw [hsi i hi0, h1, hsub i hi0 hil]
  · rw [h1, hl, ← h01]
    exact hA


/-- E1 is the start of the run; its midpoint configurations come in two kinds. -/
lemma midB_last {m : ℕ} (A : Finset V → V) {p : Fin (m + 3) → V} (hM : MidB A p) :
    E1 (step A p {lastR m}) := by
  obtain ⟨h0l, hne, hsub, hA⟩ := hM
  have hview : view p (lastR m) = {0, p 1 - p (lastR m)} := by
    apply view_pair
    · intro j
      rw [fr_of_ne lastR_ne_zero]
      by_cases hj0 : j = 0
      · subst hj0; left; rw [h0l, sub_self]
      · by_cases hjl : j = lastR m
        · left; rw [hjl, sub_self]
        · right; rw [hsub j hj0 hjl]
    · exact ⟨1, by rw [fr_of_ne lastR_ne_zero]⟩
  have hd : dest A p (lastR m) = p 1 := by
    unfold dest
    rw [hview, hA, fr_of_ne lastR_ne_zero]
    abel
  have hl : step A p {lastR m} (lastR m) = p 1 := by
    rw [step_of_mem (by simp), hd]
  have hsi : ∀ i, i ≠ lastR m → step A p {lastR m} i = p i := fun i hi =>
    step_of_not_mem (by simpa using hi)
  unfold E1
  refine ⟨?_, ?_⟩
  · rw [hsi 0 (Ne.symm lastR_ne_zero), hsi 1 lastR_ne_one.symm]
    exact fun h => hne h.symm
  · intro i hi
    by_cases hil : i = lastR m
    · rw [hil, hl, hsi 1 lastR_ne_one.symm]
    · rw [hsi i hil, hsi 1 lastR_ne_one.symm, hsub i hi hil]

/-- The collision of Lemma 5 (paper RuleB2.1 / RuleW2.1): the black group moves onto the
white robot's point and the configuration becomes MidA. -/
lemma midA_of_coll {m : ℕ} (A : Finset V → V) {p : Fin (m + 3) → V} (hE : E1 p)
    (hc : p 1 + A {0, p 0 - p 1} = p 0) : MidA A (step A p (subB m)) := by
  obtain ⟨hne, hB⟩ := hE
  obtain ⟨hd1, hd0⟩ := dest_E1 A (show E1 p from ⟨hne, hB⟩)
  have hpos : ∀ i, i ≠ 0 → i ≠ lastR m → step A p (subB m) i = p 1 + A {0, p 0 - p 1} := by
    intro i hi0 hil
    rw [step_of_mem ((mem_subB i).2 ⟨hi0, hil⟩), hd1 i hi0]
  have h0 : step A p (subB m) 0 = p 0 :=
    step_of_not_mem (fun h => ((mem_subB _).1 h).1 rfl)
  have h1 : step A p (subB m) 1 = p 0 := by
    rw [hpos 1 one_ne_zero' lastR_ne_one.symm, hc]
  have hl : step A p (subB m) (lastR m) = p (lastR m) :=
    step_of_not_mem (fun h => ((mem_subB _).1 h).2 rfl)
  refine ⟨by rw [h0, h1], ?_, ?_, ?_⟩
  · rw [hl, h0, hB _ lastR_ne_zero]
    exact fun h => hne h.symm
  · intro i hi0 hil
    rw [hpos i hi0 hil, h1]
    exact hc
  · rw [h0, hl, hB _ lastR_ne_zero]
    exact eq_sub_of_add_eq' hc

/-- Control states. -/
def Fam {m : ℕ} (A : Finset V → V) (q : (Fin (m + 3) → V) × ℕ) : Prop :=
  ((q.2 = 0 ∨ q.2 = 1) ∧ E1 q.1) ∨ ((q.2 = 2 ∨ q.2 = 4) ∧ MidA A q.1) ∨
    ((q.2 = 3 ∨ q.2 = 5) ∧ MidB A q.1)

lemma fam_k_le {m : ℕ} {A : Finset V → V} {q : (Fin (m + 3) → V) × ℕ} (h : Fam A q) :
    q.2 ≤ 5 := by
  unfold Fam at h
  rcases h with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega

lemma fam_not_gathered {m : ℕ} {A : Finset V → V} {q : (Fin (m + 3) → V) × ℕ} (h : Fam A q) :
    ¬ Gathered q.1 := by
  intro hg
  unfold Fam at h
  rcases h with ⟨_, hE⟩ | ⟨_, hM⟩ | ⟨_, hM⟩
  · exact hE.1 (hg 0 1)
  · exact hM.2.1 (hg _ _)
  · exact hM.2.1 (hg 1 0)

lemma fam_succ {m : ℕ} (A : Finset V → V) (q : (Fin (m + 3) → V) × ℕ) (h : Fam A q) :
    Fam A (step A q.1 (sched A q), nextK A q) := by
  obtain ⟨p, k⟩ := q
  unfold Fam at h ⊢
  dsimp only at h ⊢
  rcases h with ⟨hk, hE⟩ | ⟨hk, hM⟩ | ⟨hk, hM⟩
  · obtain ⟨hne, hB⟩ := hE
    obtain ⟨hd1, hd0⟩ := dest_E1 A (show E1 p from ⟨hne, hB⟩)
    rcases hk with rfl | rfl
    · by_cases hc : dest A p 1 = p 0
      · have hc' : p 1 + A {0, p 0 - p 1} = p 0 := by
          rw [← hd1 1 one_ne_zero']; exact hc
        have hs : sched A (p, 0) = subB m := by simp [sched, hc]
        have hn : nextK A (p, 0) = 2 := by simp [nextK, hc]
        rw [hs, hn]
        exact Or.inr (Or.inl ⟨Or.inl rfl, midA_of_coll A (show E1 p from ⟨hne, hB⟩) hc'⟩)
      · have hs : sched A (p, 0) = blk m := by simp [sched, hc]
        have hn : nextK A (p, 0) = 1 := by simp [nextK, hc]
        rw [hs, hn]
        have hp0 : step A p (blk m) 0 = p 0 := step_of_not_mem (fun h => ((mem_blk _).1 h) rfl)
        have hpi : ∀ i, i ≠ 0 → step A p (blk m) i = p 1 + A {0, p 0 - p 1} := fun i hi => by
          rw [step_of_mem ((mem_blk i).2 hi), hd1 i hi]
        refine Or.inl ⟨Or.inr rfl, ?_, ?_⟩
        · rw [hp0, hpi 1 one_ne_zero']
          intro h; apply hc; rw [hd1 1 one_ne_zero']; exact h.symm
        · intro i hi; rw [hpi i hi, hpi 1 one_ne_zero']
    · by_cases hc : dest A p 0 = p 1
      · have hc' : p 1 + A {0, p 0 - p 1} = p 0 := by
          rw [hd0] at hc; exact (sub_eq_iff_eq_add.mp hc).symm
        have hs : sched A (p, 1) = subB m := by simp [sched, hc]
        have hn : nextK A (p, 1) = 4 := by simp [nextK, hc]
        rw [hs, hn]
        exact Or.inr (Or.inl ⟨Or.inr rfl, midA_of_coll A (show E1 p from ⟨hne, hB⟩) hc'⟩)
      · have hs : sched A (p, 1) = {0} := by simp [sched, hc]
        have hn : nextK A (p, 1) = 0 := by simp [nextK, hc]
        rw [hs, hn]
        have hp0 : step A p {0} 0 = p 0 - A {0, p 0 - p 1} := by
          rw [step_of_mem (by simp), hd0]
        have hpi : ∀ i, i ≠ 0 → step A p {0} i = p i := fun i hi =>
          step_of_not_mem (by simpa using hi)
        refine Or.inl ⟨Or.inl rfl, ?_, ?_⟩
        · rw [hp0, hpi 1 one_ne_zero']
          intro h; apply hc; rw [hd0]; exact h
        · intro i hi; rw [hpi i hi, hpi 1 one_ne_zero']; exact hB i hi
  · rcases hk with rfl | rfl
    · have hs : sched A (p, 2) = {0} := by simp [sched]
      have hn : nextK A (p, 2) = 3 := by simp [nextK]
      rw [hs, hn]
      exact Or.inr (Or.inr ⟨Or.inl rfl, midA_white A hM⟩)
    · have hs : sched A (p, 4) = {0} := by simp [sched]
      have hn : nextK A (p, 4) = 5 := by simp [nextK]
      rw [hs, hn]
      exact Or.inr (Or.inr ⟨Or.inr rfl, midA_white A hM⟩)
  · rcases hk with rfl | rfl
    · have hs : sched A (p, 3) = {lastR m} := by simp [sched]
      have hn : nextK A (p, 3) = 1 := by simp [nextK]
      rw [hs, hn]
      exact Or.inl ⟨Or.inr rfl, midB_last A hM⟩
    · have hs : sched A (p, 5) = {lastR m} := by simp [sched]
      have hn : nextK A (p, 5) = 0 := by simp [nextK]
      rw [hs, hn]
      exact Or.inl ⟨Or.inl rfl, midB_last A hM⟩


/-! ### Fairness and the main theorem -/

/-- Successor control state from `k` with decision bit `b`. -/
def nk : ℕ → Bool → ℕ
  | 0, b => if b then 2 else 1
  | 1, b => if b then 4 else 0
  | 2, _ => 3
  | 3, _ => 1
  | 4, _ => 5
  | _, _ => 0

/-- Whether the robot class `c` (`0` white, `1` in `subB`, `2` lone black) is active in state
`k` with decision bit `b`. -/
def act (k : ℕ) (b : Bool) (c : ℕ) : Bool :=
  if k = 0 then (if b then decide (c = 1) else decide (c ≠ 0))
  else if k = 1 then (if b then decide (c = 1) else decide (c = 0))
  else if k = 2 ∨ k = 4 then decide (c = 0)
  else if k = 3 ∨ k = 5 then decide (c = 2)
  else false

/-- The class of a robot. -/
def cls {m : ℕ} (i : Fin (m + 3)) : ℕ := if i = 0 then 0 else if i = lastR m then 2 else 1

/-- The decision bit of the schedule in state `k`. -/
def dec {m : ℕ} (A : Finset V → V) (p : Fin (m + 3) → V) (k : ℕ) : Bool :=
  if k = 0 then decide (dest A p 1 = p 0) else decide (dest A p 0 = p 1)

lemma nextK_eq {m : ℕ} (A : Finset V → V) (q : (Fin (m + 3) → V) × ℕ) :
    nextK A q = nk q.2 (dec A q.1 q.2) := by
  obtain ⟨p, k⟩ := q
  dsimp only
  rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [nextK, nk, dec]

lemma mem_sched_iff {m : ℕ} (A : Finset V → V) (q : (Fin (m + 3) → V) × ℕ) (hq : q.2 ≤ 5)
    (i : Fin (m + 3)) : i ∈ sched A q ↔ act q.2 (dec A q.1 q.2) (cls i) = true := by
  obtain ⟨p, k⟩ := q
  dsimp only at hq ⊢
  interval_cases k <;> by_cases hD : dest A p 1 = p 0 <;> by_cases hD' : dest A p 0 = p 1 <;>
    by_cases h0 : i = 0 <;> by_cases hl : i = lastR m <;>
    simp [sched, act, dec, cls, mem_subB, mem_blk, h0, hl, hD, hD', lastR_ne_zero,
      Ne.symm lastR_ne_zero]

lemma window_aux : ∀ k, k < 6 → ∀ c, c < 3 → ∀ b0 b1 b2 b3 : Bool,
    act k b0 c = true ∨ act (nk k b0) b1 c = true ∨ act (nk (nk k b0) b1) b2 c = true ∨
      act (nk (nk (nk k b0) b1) b2) b3 c = true := by
  decide

/-- The E1 loop of Lemma 5 (paper, Schedule 2) is an invariant: the robots never gather, and
every robot is activated infinitely often. -/
theorem e1_fair_never_gathers {m : ℕ} (A : Finset V → V) (p0 : Fin (m + 3) → V)
    (h0 : E1 p0) :
    Fair (schedule A p0) ∧ ∀ t, ¬ Gathered (cfg A p0 t).1 := by
  have hfam : ∀ t, Fam A (cfg A p0 t) := by
    intro t
    induction t with
    | zero => exact Or.inl ⟨Or.inl rfl, h0⟩
    | succ t ih => exact fam_succ A (cfg A p0 t) ih
  have hk : ∀ t, (cfg A p0 t).2 ≤ 5 := fun t => fam_k_le (hfam t)
  refine ⟨?_, fun t => fam_not_gathered (hfam t)⟩
  intro i t
  have hc : cls i < 3 := by
    unfold cls; split_ifs <;> omega
  have e1 : nk (cfg A p0 t).2 (dec A (cfg A p0 t).1 (cfg A p0 t).2) = (cfg A p0 (t + 1)).2 :=
    (nextK_eq A (cfg A p0 t)).symm
  have e2 : nk (cfg A p0 (t + 1)).2 (dec A (cfg A p0 (t + 1)).1 (cfg A p0 (t + 1)).2) =
      (cfg A p0 (t + 1 + 1)).2 := (nextK_eq A (cfg A p0 (t + 1))).symm
  have e3 : nk (cfg A p0 (t + 1 + 1)).2 (dec A (cfg A p0 (t + 1 + 1)).1 (cfg A p0 (t + 1 + 1)).2) =
      (cfg A p0 (t + 1 + 1 + 1)).2 := (nextK_eq A (cfg A p0 (t + 1 + 1))).symm
  have key := window_aux (cfg A p0 t).2 (by have := hk t; omega) (cls i) hc
    (dec A (cfg A p0 t).1 (cfg A p0 t).2) (dec A (cfg A p0 (t + 1)).1 (cfg A p0 (t + 1)).2)
    (dec A (cfg A p0 (t + 1 + 1)).1 (cfg A p0 (t + 1 + 1)).2)
    (dec A (cfg A p0 (t + 1 + 1 + 1)).1 (cfg A p0 (t + 1 + 1 + 1)).2)
  rw [e1, e2, e3] at key
  rcases key with h | h | h | h
  · exact ⟨t, le_refl _, (mem_sched_iff A _ (hk t) i).2 h⟩
  · exact ⟨t + 1, by omega, (mem_sched_iff A _ (hk (t + 1)) i).2 h⟩
  · exact ⟨t + 1 + 1, by omega, (mem_sched_iff A _ (hk (t + 1 + 1)) i).2 h⟩
  · exact ⟨t + 1 + 1 + 1, by omega, (mem_sched_iff A _ (hk (t + 1 + 1 + 1)) i).2 h⟩

end MobilityMatters.Variants.Gathering.NoMultiplicityHaiku
