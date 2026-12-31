module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.CompleteFsyncStrong
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.CompleteRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.CompleteFsyncStrong
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.CompleteRr

@[expose] public section

/-!
# Gathering on complete graphs: the impossibilities (12 Nov 2026)

Audit #266 (ruling of 20 Nov 2026) restated the three rows these witnesses served; the rows
are STATED ONLY, and this file proves them on one class or one instance each:

* `obligation_lb_Cicerone2025Gathering_complete_rr_0` and `obligation_optimal_time_complete_rr`
  now quantify over the occupancies (`Models.occClass_complete_rr`, [Cicerone2025Gathering] §3
  p.4, Theorem 2 p.6).  `complete_rr_occ3` proves the impossibility on the one occupancy
  `⟨3, {0, 1}⟩` of `K₃`, and `lb_complete_rr_0_on_occ3` the row for the family made of that one
  class.  Instance: `K₃`, robots `a, b` on node `0`, `c` on node `1`, the round-robin order
  `a, c, b`.  The adversary's frames are **canonical** (the robot's node, the other occupied
  node, the empty node), so the rule is two answers: `r₂` at the view `[1,1,0]` (two occupied
  nodes) and `r₃` at `[1,1,1]`.  `r₂ = 0` (stay): nobody ever moves.  `r₂ = 2` (to the empty
  node): no configuration of three robots on `K₃` is ever gathered by one such move.
  `r₂ = 1` (to the other occupied node): the run is periodic with period `6`, and every
  configuration of the period has two occupied nodes.
* `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0` is now per instance on the
  ungatherable starts (`Models.unsolvableStart_complete_fsync_strong`, Theorems 1 and 10).
  `w4_unsolvable` is the inhabitation witness and `lb_complete_fsync_strong_0_on_w4` the row on
  the one instance `K₄`, two robots on nodes `0, 1`.  The frames are mirror images
  (`x, y, z₁, z₂` and `y, x, z₂, z₁`), so whatever the rule answers the two robots stay on
  different nodes.
* `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1` is now on the Fibonacci starts
  (`Models.fibStart_complete_fsync_strong`); `w5_fib` and `w5_solvable` show that its class
  meets the gatherable class (`ℓ = 4`: three robots on `K₅`).

The former readings (`QuestionT`: no rule gathers every admitted start) are kept as
`questionT_complete_rr` and `questionT_complete_fsync_strong`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Complete

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 1. `K₃`: canonical frames -/

/-- The other occupied node seen from robot `j` (the node of the first robot elsewhere; `x + 1`
if there is none). -/
def other3 (c : Fin 3 → Fin 3) (j : Fin 3) : Fin 3 :=
  if c 0 ≠ c j then c 0 else if c 1 ≠ c j then c 1 else if c 2 ≠ c j then c 2 else c j + 1

/-- The third node. -/
def third3 (x y : Fin 3) : Fin 3 := ⟨(3 - x.val - y.val) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The canonical frame of robot `j`: its node, the other occupied node, the third node. -/
def canonF (c : Fin 3 → Fin 3) (j : Fin 3) : Fin 3 → Fin 3 :=
  ![c j, other3 c j, third3 (c j) (other3 c j)]

/-- Its inverse. -/
def canonI (c : Fin 3 → Fin 3) (j : Fin 3) (v : Fin 3) : Fin 3 :=
  if v = c j then 0 else if v = other3 c j then 1 else 2

/-- Left inverse of the canonical frame: for every configuration `c` on `Fin 3`, every robot `j`, and every frame index `z`, applying `canonI c j` after `canonF c j` returns `z`. -/
theorem canon_left : ∀ c : Fin 3 → Fin 3, ∀ j z, canonI c j (canonF c j z) = z := by decide

/-- Right inverse of the canonical frame: for every configuration `c` on `Fin 3`, every robot `j`, and every node `v`, applying `canonF c j` after `canonI c j` returns `v`. -/
theorem canon_right : ∀ c : Fin 3 → Fin 3, ∀ j v, canonF c j (canonI c j v) = v := by decide

/-- The canonical frame as a bijection. -/
def canonE (c : Fin 3 → Fin 3) (j : Fin 3) : Equiv.Perm (Fin 3) where
  toFun := canonF c j
  invFun := canonI c j
  left_inv := canon_left c j
  right_inv := canon_right c j

/-- The number of occupied nodes. -/
def occ3 (c : Fin 3 → Fin 3) : ℕ := (Finset.univ.image c).card

/-- **The canonical views**: two occupied nodes give `[1,1,0]`, three give `[1,1,1]`. -/
theorem view_canon : ∀ c : Fin 3 → Fin 3, ∀ j : Fin 3,
    (occ3 c = 2 → cview .none c (canonE c j) = ![1, 1, 0]) ∧
    (occ3 c = 3 → cview .none c (canonE c j) = ![1, 1, 1]) := by
  decide

/-- An ungathered configuration `c` on `Fin 3` occupies either two or three nodes: `occ3 c = 2 ∨ occ3 c = 3`. The hypothesis `¬ Gathered c` excludes the single-occupied-node case. -/
theorem occ_of_not_gathered : ∀ c : Fin 3 → Fin 3, ¬ Gathered c → occ3 c = 2 ∨ occ3 c = 3 := by
  unfold Gathered; decide

/-- The abstract step: robot `j` moves to the frame index `r₂` (two occupied nodes) or `r₃`. -/
def stepA (c : Fin 3 → Fin 3) (j : Fin 3) (r₂ r₃ : Fin 3) : Fin 3 → Fin 3 :=
  Function.update c j (canonF c j (if occ3 c = 2 then r₂ else r₃))

/-! ## 2. The execution on `K₃` -/

/-- The instance: `K₃`, three robots, `a, b` on node `0`, `c` on node `1`. -/
def w3 : CInstance where
  n := 3
  three_le := le_rfl
  k := 3
  one_le := by norm_num
  start := ![0, 0, 1]

/-- The round-robin order `a, c, b`. -/
def π3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The robot activated in round `t`. -/
def act3 (t : ℕ) : Fin 3 := π3 ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The frame index of an answer, on `K₃`. -/
def idx3 (m : ℕ) : Fin 3 := ⟨m % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The positions of the run of the rule `u`. -/
def pos3 (u : CRule) : ℕ → Fin 3 → Fin 3
  | 0 => ![0, 0, 1]
  | t + 1 => Function.update (pos3 u t) (act3 t)
      (canonF (pos3 u t) (act3 t) (idx3 (u.move 3 (cview .none (pos3 u t) (canonE (pos3 u t) (act3 t))))))

/-- While the run is not gathered, it follows the abstract step. -/
theorem pos3_step (u : CRule) (t : ℕ) (h : ¬ Gathered (pos3 u t)) :
    pos3 u (t + 1) = stepA (pos3 u t) (act3 t) (idx3 (u.move 3 ![1, 1, 0])) (idx3 (u.move 3 ![1, 1, 1])) := by
  show Function.update _ _ _ = _
  unfold stepA
  rcases occ_of_not_gathered _ h with h2 | h3
  · rw [(view_canon _ _).1 h2, if_pos h2]
  · rw [(view_canon _ _).2 h3, if_neg (by omega)]

/-- The six configurations of the period when `r₂ = 1`. -/
def orbit : Fin 6 → (Fin 3 → Fin 3) :=
  ![![0, 0, 1], ![1, 0, 1], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 1, 1]]

/-- One abstract step advances the period: for `i : Fin 6` and any `r₃`, `stepA (orbit i) (π3 ⟨i.val % 3, _⟩) 1 r₃` is `orbit ⟨(i.val + 1) % 6, _⟩`. The activated robot is `π3 ⟨i.val % 3, _⟩`, and the first answer is fixed to `1`; `r₃` is the unused answer used only when the configuration has three occupied nodes. -/
theorem orbit_step : ∀ (i : Fin 6) (r₃ : Fin 3),
    stepA (orbit i) (π3 ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩) 1 r₃ =
      orbit ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩ := by
  decide

/-- Every configuration in the six-step `orbit` is ungathered: `¬ Gathered (orbit i)` for all `i : Fin 6`. -/
theorem orbit_not_gathered : ∀ i : Fin 6, ¬ Gathered (orbit i) := by
  unfold Gathered; decide

/-- From an ungathered configuration `c`, an abstract step by robot `j` with first answer `2` and arbitrary second answer `r₃` remains ungathered. The hypothesis `¬ Gathered c` is what makes the step use the first answer when `occ3 c = 2`. -/
theorem empty_step : ∀ (c : Fin 3 → Fin 3) (j r₃ : Fin 3), ¬ Gathered c → ¬ Gathered (stepA c j 2 r₃) := by
  unfold Gathered; decide

/-- From the start configuration `![0, 0, 1]`, an abstract step by any robot `j` with first answer `0` leaves the configuration unchanged; the second answer `r₃` is unused because this configuration has two occupied nodes. -/
theorem stay_step : ∀ j r₃ : Fin 3, stepA ![0, 0, 1] j 0 r₃ = ![0, 0, 1] := by decide

/-- **The run of every rule on `w3` is never gathered.** -/
theorem pos3_never (u : CRule) : ∀ t, ¬ Gathered (pos3 u t) := by
  have h0 : ¬ Gathered (pos3 u 0) := by
    show ¬ Gathered (![0, 0, 1] : Fin 3 → Fin 3); unfold Gathered; decide
  obtain ⟨r₂, hr2⟩ : ∃ r, idx3 (u.move 3 ![1, 1, 0]) = r := ⟨_, rfl⟩
  have hr : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by fin_cases r₂ <;> simp
  rcases hr with h | h | h
  · -- stay: the start forever
    have : ∀ t, pos3 u t = ![0, 0, 1] := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
        rw [pos3_step u t (ih ▸ h0), ih, hr2, h]; exact stay_step _ _
    intro t; rw [this t]; exact h0
  · -- to the other occupied node: the period of six
    have : ∀ t, pos3 u t = orbit ⟨t % 6, Nat.mod_lt _ (by norm_num)⟩ := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
        rw [pos3_step u t (ih ▸ orbit_not_gathered _), ih, hr2, h]
        have hact : act3 t = π3 ⟨(t % 6) % 3, Nat.mod_lt _ (by norm_num)⟩ := by
          unfold act3; congr 2; omega
        rw [hact, orbit_step]
        congr 1
        exact Fin.ext (show (t % 6 + 1) % 6 = (t + 1) % 6 by omega)
    intro t; rw [this t]; exact orbit_not_gathered _
  · -- to the empty node: never gathered
    intro t; induction t with
    | zero => exact h0
    | succ t ih => rw [pos3_step u t ih, hr2, h]; exact empty_step _ _ _ ih

/-- The round-robin schedule `a, c, b`. -/
def sched3 : RoundSchedule (Fin 3) := fun t => {act3 t}

/-- The schedule `sched3` is allowed by the `complete_rr` axes: it is sequential and round-robin with respect to the order `π3` (the `a, c, b` order). -/
theorem sched3_ok : Models.axes_complete_rr.scheduler.allows Models.axes_complete_rr.order sched3 := by
  show IsSequential sched3 ∧ RoundRobin sched3
  refine ⟨⟨fun t => ⟨act3 t, rfl⟩, fun a t => ?_⟩, ⟨π3, fun t j hj => ?_⟩⟩
  · obtain ⟨i, rfl⟩ : ∃ i, π3 i = a := ⟨π3.symm a, by simp⟩
    refine ⟨3 * t + i.val, by omega, ?_⟩
    show π3 i ∈ ({act3 (3 * t + i.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    unfold act3; congr 1; ext; simp; omega
  · show ({act3 t} : Set (Fin 3)) = {π3 j}
    unfold act3; congr 2; ext; simp [hj]

/-- **The execution of every rule on `w3`.** -/
def exec3 (u : CRule) : CExecution Models.axes_complete_rr w3 u where
  pos := pos3 u
  active := sched3
  frame t j := canonE (pos3 u t) j
  frame_fix t j := rfl
  start := rfl
  step_active t j hj := by
    have hj' : j = act3 t := hj
    subst hj'
    show Function.update _ _ _ (act3 t) = _
    rw [Function.update_self]; rfl
  step_idle t j hj := by
    have hj' : j ≠ act3 t := hj
    exact Function.update_of_ne (show (j : Fin 3) ≠ act3 t from hj') _ _
  sched := sched3_ok

/-- No rule `u` solves the instance `w3` under `Models.axes_complete_rr`: `¬ cSolves Models.axes_complete_rr u w3`. This follows from `pos3_never` applied to the execution `exec3 u`. -/
theorem not_solves3 (u : CRule) : ¬ cSolves Models.axes_complete_rr u w3 := fun h =>
  not_gathers_of_forall (pos3_never u) (h.2 (exec3 u))

/-- **The occupancy `{0, 1}` of `K₃` holds `w3`**: the inhabitation witness of the class. -/
theorem w3_class : Models.occClass_complete_rr ⟨3, {0, 1}⟩ w3 :=
  ⟨by decide, rfl, by decide⟩

/-- **[Cicerone2025Gathering] Theorem 2 on the occupancy `{0, 1}` of `K₃`**: no rule gathers
every placement of that occupancy under round robin without multiplicity detection. -/
theorem complete_rr_occ3 :
    QuestionOnT Models.model_complete_rr (Models.occClass_complete_rr ⟨3, {0, 1}⟩)
      Bound.finite Bound.finite Bound.finite Bound.finite :=
  QuestionOnT.of_forall fun u _ _ => ⟨w3, ⟨trivial, trivial⟩, w3_class, not_solves3 u⟩

/-- **The lower-bound row of `complete-rr` for the family of the one occupancy `⟨3, {0, 1}⟩`**
(not the row, which takes every occupancy: STATED ONLY, audit #266). -/
theorem lb_complete_rr_0_on_occ3 :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_complete_rr_0
      Models.model_complete_rr Models.model_complete_rr_assumptions
      (fun (_ : Unit) => Models.occClass_complete_rr ⟨3, {0, 1}⟩) :=
  fun _ => complete_rr_occ3

/-- **The optimality row of `complete-rr`, on the same one occupancy** (not the row). -/
theorem optimal_time_complete_rr_on_occ3 :
    Claims.gathering_oblivious_graphs.obligation_optimal_time_complete_rr
      Models.model_complete_rr Models.model_complete_rr_assumptions
      (fun (_ : Unit) => Models.occClass_complete_rr ⟨3, {0, 1}⟩) :=
  fun _ => complete_rr_occ3

/-- **The former reading of the `complete-rr` rows** (`QuestionT`, before audit #266): no rule
gathers every admitted start. -/
theorem questionT_complete_rr :
    QuestionT Models.model_complete_rr Bound.finite Bound.finite Bound.finite Bound.finite := by
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact not_solves3 u (hall w3 ⟨trivial, trivial⟩)

/-! ## 3. `K₄` under FSYNC: two robots that never meet -/

/-- The first free node. -/
def z1 (x y : Fin 4) : Fin 4 := if 0 ≠ x ∧ 0 ≠ y then 0 else if 1 ≠ x ∧ 1 ≠ y then 1 else 2

/-- The last free node. -/
def z2 (x y : Fin 4) : Fin 4 := if 3 ≠ x ∧ 3 ≠ y then 3 else if 2 ≠ x ∧ 2 ≠ y then 2 else 1

/-- The mirrored frames: `x, y, z₁, z₂` for robot `0`, `y, x, z₂, z₁` for robot `1` (a
translation when the robots stand together, which the run never meets). -/
def frF (c : Fin 2 → Fin 4) (j : Fin 2) : Fin 4 → Fin 4 :=
  if c 0 = c 1 then fun z => c j + z
  else if j = 0 then ![c 0, c 1, z1 (c 0) (c 1), z2 (c 0) (c 1)]
  else ![c 1, c 0, z2 (c 0) (c 1), z1 (c 0) (c 1)]

/-- The inverse lookup for the mirrored frame `frF`: for configuration `c` on `Fin 2 → Fin 4`, robot `j`, and node `v`, it returns the frame index whose `frF c j` image is `v`. When the two robots coincide (`c 0 = c 1`) it is subtraction by `c j`; otherwise it tests `v` against `frF c j 0`, `frF c j 1`, and `frF c j 2`, defaulting to `3`. -/
def frI (c : Fin 2 → Fin 4) (j : Fin 2) (v : Fin 4) : Fin 4 :=
  if c 0 = c 1 then v - c j
  else if v = frF c j 0 then 0 else if v = frF c j 1 then 1 else if v = frF c j 2 then 2 else 3

/-- Left inverse of the mirrored frame: for every configuration `c` on `Fin 2 → Fin 4`, every robot `j`, and every frame index `z`, applying `frI c j` after `frF c j` returns `z`. -/
theorem fr_left : ∀ c : Fin 2 → Fin 4, ∀ j z, frI c j (frF c j z) = z := by decide

/-- Right inverse of the mirrored frame: for every configuration `c` on `Fin 2 → Fin 4`, every robot `j`, and every node `v`, applying `frF c j` after `frI c j` returns `v`. -/
theorem fr_right : ∀ c : Fin 2 → Fin 4, ∀ j v, frF c j (frI c j v) = v := by decide

def frE (c : Fin 2 → Fin 4) (j : Fin 2) : Equiv.Perm (Fin 4) where
  toFun := frF c j
  invFun := frI c j
  left_inv := fr_left c j
  right_inv := fr_right c j

theorem fr_zero : ∀ c : Fin 2 → Fin 4, ∀ j, frF c j 0 = c j := by decide

theorem view4 : ∀ c : Fin 2 → Fin 4, ∀ j : Fin 2, c 0 ≠ c 1 →
    cview .strong c (frE c j) = ![1, 1, 0, 0] := by
  decide

theorem apart4 : ∀ (c : Fin 2 → Fin 4) (r : Fin 4), c 0 ≠ c 1 → frF c 0 r ≠ frF c 1 r := by
  decide

/-- The instance: `K₄`, two robots on nodes `0, 1`. -/
def w4 : CInstance where
  n := 4
  three_le := by norm_num
  k := 2
  one_le := by norm_num
  start := ![0, 1]

/-- The frame index of an answer, on `K₄`. -/
def idx4 (m : ℕ) : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The positions of the run of the rule `u` under FSYNC. -/
def pos4 (u : CRule) : ℕ → Fin 2 → Fin 4
  | 0 => ![0, 1]
  | t + 1 => fun j => frF (pos4 u t) j (idx4 (u.move 4 (cview .strong (pos4 u t) (frE (pos4 u t) j))))

theorem pos4_apart (u : CRule) : ∀ t, pos4 u t 0 ≠ pos4 u t 1 := by
  intro t
  induction t with
  | zero => show (![0, 1] : Fin 2 → Fin 4) 0 ≠ ![0, 1] 1; decide
  | succ t ih =>
    show frF _ 0 (idx4 (u.move 4 (cview .strong _ (frE _ 0)))) ≠
      frF _ 1 (idx4 (u.move 4 (cview .strong _ (frE _ 1))))
    rw [view4 _ 0 ih, view4 _ 1 ih]
    exact apart4 _ _ ih

def exec4 (u : CRule) : CExecution Models.axes_complete_fsync_strong w4 u where
  pos := pos4 u
  active := fun _ => Set.univ
  frame t j := frE (pos4 u t) j
  frame_fix t j := fr_zero (pos4 u t) j
  start := rfl
  step_active _ _ _ := rfl
  step_idle _ j hj := absurd (Set.mem_univ j) hj
  sched := fun _ => rfl

/-- **No rule gathers `w4`** under FSYNC with strong multiplicity detection. -/
theorem w4_fails (u : CRule) : ¬ cSolves Models.axes_complete_fsync_strong u w4 := fun hsol =>
  not_gathers_of_forall (fun t hg => pos4_apart u t (hg 0 1)) (hsol.2 (exec4 u))

/-- **`w4` is ungatherable in the sense of [Cicerone2021Gathering] Theorem 10**: `k = 2` and the
least prime factor `2` is at most the `2` empty nodes.  The inhabitation witness of the class. -/
theorem w4_unsolvable : Models.unsolvableStart_complete_fsync_strong w4 :=
  ⟨le_rfl, Or.inr (by
    show Nat.minFac 2 ≤ 4 - 2
    exact (Nat.minFac_le (by norm_num)).trans (by norm_num))⟩

/-- **The lower-bound row of `complete-fsync-strong` on the one instance `w4`** (not the row,
which takes every ungatherable start: STATED ONLY, audit #266). -/
theorem lb_complete_fsync_strong_0_on_w4 :
    Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0
      Models.model_complete_fsync_strong Models.model_complete_fsync_strong_assumptions
      (fun w => w = w4) := by
  rintro u w - rfl
  exact w4_fails u

/-- **The former reading of the row** (`QuestionT`, before audit #266): no rule gathers every
admitted (dispersed) start under FSYNC with strong multiplicity detection. -/
theorem questionT_complete_fsync_strong :
    QuestionT Models.model_complete_fsync_strong Bound.finite Bound.finite Bound.finite
      Bound.finite := by
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact w4_fails u (hall w4 ⟨by show Function.Injective (![0, 1] : Fin 2 → Fin 4); decide, trivial⟩)

/-! ## 4. Non-vacuity, and the `Ω(log k)` row -/

/-- The rule that never moves. -/
def stayRule : CRule := ⟨fun _ _ => 0⟩

/-- One robot, at node `0`. -/
def w1 (n : ℕ) (hn : 3 ≤ n) : CInstance where
  n := n
  three_le := hn
  k := 1
  one_le := le_rfl
  start := fun _ => ⟨0, by omega⟩

theorem w1_inj (n : ℕ) (hn : 3 ≤ n) : Function.Injective (w1 n hn).start :=
  fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; simp [w1] at *; omega)

/-- **The rule that never moves gathers one robot**, under every scheduler. -/
theorem stay_solves (axes : GatherAxes) (n : ℕ) (hn : 3 ≤ n)
    (hok : axes.initial.cOk (w1 n hn).start) : cSolves axes stayRule (w1 n hn) := by
  refine ⟨hok, fun e => ⟨0, e.pos 0 ⟨0, (w1 n hn).one_le⟩, fun t _h j => ?_⟩⟩
  clear _h
  have hj : j = ⟨0, (w1 n hn).one_le⟩ := Fin.ext (by have := j.isLt; simp [w1] at this; omega)
  subst hj
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ha : (⟨0, (w1 n hn).one_le⟩ : Fin (w1 n hn).k) ∈ e.active t
    · rw [e.step_active t _ ha, ← ih, ← e.frame_fix t]
      congr 1
    · rw [e.step_idle t _ ha, ih]

/-- **Non-vacuity of the `complete-rr` rows**: a rule meets the goal on an admitted instance. -/
theorem complete_rr_met : ∃ u w, Models.model_complete_rr.admits u w ∧ Models.model_complete_rr.Solves u w :=
  ⟨stayRule, w1 3 le_rfl, trivial, stay_solves _ 3 le_rfl trivial⟩

/-- **Non-vacuity of the `complete-fsync-strong` row**: a rule meets the goal on an admitted
instance. -/
theorem complete_fsync_strong_met : ∃ u w, Models.model_complete_fsync_strong.admits u w ∧
    Models.model_complete_fsync_strong.Solves u w :=
  ⟨stayRule, w1 3 le_rfl, w1_inj 3 le_rfl, stay_solves _ 3 le_rfl (w1_inj 3 le_rfl)⟩

/-- Three robots on `K₅`: the Fibonacci start `ℓ = 4` (`F₄ = 3`, `F₅ = 5`). -/
def w5 : CInstance where
  n := 5
  three_le := by norm_num
  k := 3
  one_le := by norm_num
  start := ![0, 1, 2]

/-- **The class of the `Ω(log k)` row is inhabited**: `w5` is a Fibonacci start. -/
theorem w5_fib : Models.fibStart_complete_fsync_strong w5 :=
  ⟨4, le_rfl, by decide, by decide⟩

/-- **`w5` meets the gatherability criterion of [Cicerone2021Gathering] Theorem 10** (`3` is
prime and exceeds the `2` empty nodes): the Fibonacci class meets the class
`solvableStart_complete_fsync_strong`.  This is the arithmetic criterion only: no rule of the
engine is shown here to gather `w5`, so the non-vacuity of the `Ω(log k)` row in the engine is
not proved. -/
theorem w5_solvable : Models.solvableStart_complete_fsync_strong w5 := by
  refine ⟨show 2 ≤ 3 by norm_num, show 3 < 5 by norm_num, ?_⟩
  show 5 - 3 < Nat.minFac 3
  rw [Nat.Prime.minFac_eq Nat.prime_three]
  norm_num

theorem w5_dispersed : Function.Injective w5.start := by
  show Function.Injective (![0, 1, 2] : Fin 3 → Fin 5)
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.Complete
