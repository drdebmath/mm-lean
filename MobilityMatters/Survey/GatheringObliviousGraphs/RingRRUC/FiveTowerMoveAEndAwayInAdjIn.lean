module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import Mathlib.Data.Fin.Tuple.Sort
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IasAr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IasFTwoCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, EndAway: InAdjIn

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_moveA_endAway_InAdjIn` → PROVED.

Proof (hub task 1548). Each robot gets a label: `0` for one robot `r` on `0`, `1` for the
robots initially on `1`, `2` for those on `3`, `3` for the other robots on `0`. The round-robin
order `σ = Tuple.sort label` lists the robots by label: `r` first, then the `1`-block, the
`3`-block and the remaining `0`-block. The positions are given in closed form (`iaPos`). The
count of activations of robot `x` before round `t` is `t / k + [σ⁻¹ x < t % k]` (`iaCnt`). A
robot not yet activated is at its start. After `a ≥ 1` activations, a robot of the `1`-block is
on `0` for odd `a` and on `4` for even `a`; every other robot is on `4` for odd `a` and on `0`
for even `a`.
First epoch: `r` moves `0 → 4` (view `{0,1,3}`, `h1`). Then the `1`-block moves `1 → 0` on four
consecutive nodes `3,4,0,1` (end view `{0,2,3,4}`, `hE2`). Then the `3`-block moves `3 → 4` on
three consecutive nodes `3,4,0` (`hceIn`). The remaining `0`-block moves `0 → 4` on the two
adjacent nodes `4,0` (`hadjIn`). From then on all robots are on `{0,4}` and each activated robot
crosses to the other node (`hadjIn`).
**Invariant** (formalised as `ia_three` before the two-node view is used): the robots `r`,
`b1` and `c3` (labels `0,1,2`) have activation counts `a ≥ b ≥ c ≥ a - 1`, because the
activated indices form an interval. Equal positions would need `a`, `b` of different parity and
`b`, `c` of different parity, which is impossible. So both nodes stay occupied and no
configuration is gathered. The hypotheses `h3`, `h2`, `hE1` and `hIs` are not used: the run
never meets those views.

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (this case) | `fiveTower_moveA_endAway_InAdjIn` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Finite facts on the ring of five nodes. -/

theorem ia_f_ne : ∀ m, m = 5 → (0 : ZMod m) ≠ 1 ∧ (0 : ZMod m) ≠ 3 ∧ (0 : ZMod m) ≠ 4 ∧
    (1 : ZMod m) ≠ 3 ∧ (1 : ZMod m) ≠ 4 ∧ (3 : ZMod m) ≠ 4 := by
  rintro m rfl
  decide

/-- Finite view and move facts for a robot on node `0` in the ring of five nodes (`m = 5`).
The first part rewrites, for the `true` orientation, the occupancy test for the view set `{0, 1, 3}`
seen from `0` as the test `z = 0 ∨ z = 1 ∨ z = 3` on the offset `z`. The second part says a
backward move from `0` lands on `4`. -/
theorem ia_f_start : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((0 : ZMod m) + sign true * z = 0 ∨ (0 : ZMod m) + sign true * z = 1 ∨
      (0 : ZMod m) + sign true * z = 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4 := by
  rintro m rfl
  decide

/-- Finite view and move facts for a robot on node `1` in the ring of five nodes (`m = 5`).
The first part rewrites, for the `true` orientation, the occupancy test for the view set
`{0, 1, 3, 4}` seen from `1` as the test `z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4` on the offset `z`.
The second part says a backward move from `1` lands on `0`. -/
theorem ia_f_one : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((1 : ZMod m) + sign true * z = 0 ∨ (1 : ZMod m) + sign true * z = 1 ∨
      (1 : ZMod m) + sign true * z = 3 ∨ (1 : ZMod m) + sign true * z = 4) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ∧
    (1 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 0 := by
  rintro m rfl
  decide

/-- Finite view and move facts for a robot on node `3` in the ring of five nodes (`m = 5`).
The first two parts rewrite the occupancy test for the view set `{0, 3, 4}` seen from `3`:
for the `true` orientation it is `z = 0 ∨ z = 1 ∨ z = 2`, and for the `false` orientation it is
`z = 0 ∨ z = 3 ∨ z = 4`. The last two parts say that a forward move from `3` under `true`, and a
backward move from `3` under `false`, both land on `4`. -/
theorem ia_f_three : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((3 : ZMod m) + sign true * z = 0 ∨ (3 : ZMod m) + sign true * z = 3 ∨
      (3 : ZMod m) + sign true * z = 4) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((3 : ZMod m) + sign false * z = 0 ∨ (3 : ZMod m) + sign false * z = 3 ∨
      (3 : ZMod m) + sign false * z = 4) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) ∧
    (3 : ZMod m) + sign true * (Move.delta Move.fwd : ZMod m) = 4 ∧
    (3 : ZMod m) + sign false * (Move.delta Move.bwd : ZMod m) = 4 := by
  exact iasc_f_three

/-- Finite view and move facts for the two-node phase in the ring of five nodes (`m = 5`).
The first four parts rewrite the occupancy test for the view set `{0, 4}` seen from `0` and
from `4`, for both orientations. The last four parts say that the moves cross between the two
nodes: from `0`, backward under `true` and forward under `false` land on `4`; from `4`, forward
under `true` and backward under `false` land on `0`. -/
theorem ia_f_two : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((0 : ZMod m) + sign true * z = 0 ∨ (0 : ZMod m) + sign true * z = 4)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 4 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((0 : ZMod m) + sign false * z = 0 ∨ (0 : ZMod m) + sign false * z = 4)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((4 : ZMod m) + sign true * z = 0 ∨ (4 : ZMod m) + sign true * z = 4)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((4 : ZMod m) + sign false * z = 0 ∨ (4 : ZMod m) + sign false * z = 4)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 4 then 1 else 0) ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4 ∧
    (0 : ZMod m) + sign false * (Move.delta Move.fwd : ZMod m) = 4 ∧
    (4 : ZMod m) + sign true * (Move.delta Move.fwd : ZMod m) = 0 ∧
    (4 : ZMod m) + sign false * (Move.delta Move.bwd : ZMod m) = 0 := by
  exact iasc_f_two

/-- On two adjacent occupied nodes `4, 0`, every robot has a frame that sends it to the other
node (`hadjIn`). -/
theorem ia_adj (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hadjIn : alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 4 then 1 else 0) = .bwd)
    (c : Fin alg.robots → ZMod n) (hP : ∀ x, (x = 0 ∨ x = 4) ↔ ∃ i, c i = x)
    (j : Fin alg.robots) :
    (c j = 0 → ∃ o, dest .none alg c o j = 4) ∧ (c j = 4 → ∃ o, dest .none alg c o j = 0) := by
  exact iasc_adj alg h5 hadjIn c hP j

/-! ## The order, the activation counts and the positions -/

/-- The label of a robot: `0` for `r`, `1` on `1`, `2` on `3`, `3` for the other robots. -/
def iaLab {k n : ℕ} (r : Fin k) (S : Fin k → ZMod n) (j : Fin k) : ℕ :=
  if j = r then 0 else if S j = 1 then 1 else if S j = 3 then 2 else 3

/-- The robot activated in round `t` (round robin in the order `σ`). -/
def iaAct (k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  σ ⟨t % k, Nat.mod_lt t hk⟩

/-- Round robin in the order `σ`. -/
def iaSched (k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {iaAct k hk σ t}

/-- The schedule `iaSched k hk σ` is allowed by `axes` when `hs` gives the sequential scheduler
and `ho` gives round-robin order: in each round exactly one robot, `iaAct k hk σ t`, is
activated, every robot is activated fairly, and the activation order follows `σ`. -/
theorem iaSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (iaSched k hk σ) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, σ, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (σ.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [iaSched, iaAct, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [iaSched, iaAct, hj]

/-- The number of activations of robot `x` in the rounds before `t`. -/
def iaCnt {k : ℕ} (σ : Equiv.Perm (Fin k)) (t : ℕ) (x : Fin k) : ℕ :=
  t / k + if (σ.symm x).val < t % k then 1 else 0

/-- The node after `a ≥ 1` activations: `b` says the robot is of the `1`-block. -/
def iaW {n : ℕ} (a : ℕ) (b : Bool) : ZMod n := if (a % 2 == 1) = b then 0 else 4

/-- The positions of the run. -/
def iaPos {k n : ℕ} (S : Fin k → ZMod n) (lab : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (t : ℕ)
    (x : Fin k) : ZMod n :=
  if iaCnt σ t x = 0 then S x else iaW (iaCnt σ t x) (lab x == 1)

/-- Thin application of `rrCount_succ`. -/
theorem ia_ar (k t i : ℕ) (hk : 0 < k) (hi : i < k) :
    (t + 1) / k + (if i < (t + 1) % k then 1 else 0) =
      t / k + (if i < t % k then 1 else 0) + (if t % k = i then 1 else 0) :=
  rrCount_succ k t i hk hi

/-- One more round increases the activation count `iaCnt σ t x` of robot `x` by one exactly when
`x` is the robot activated in round `t` (`iaAct k hk σ t = x`), and leaves it unchanged
otherwise. -/
theorem ia_cnt_succ {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) (t : ℕ) (x : Fin k) :
    iaCnt σ (t + 1) x = iaCnt σ t x + if iaAct k hk σ t = x then 1 else 0 := by
  have hiff : (iaAct k hk σ t = x) ↔ t % k = (σ.symm x).val := by
    rw [iaAct, ← Equiv.eq_symm_apply, Fin.ext_iff]
  simp only [iaCnt, hiff]
  exact ia_ar k t _ hk (σ.symm x).isLt

/-- If `hx` says robot `x` is not the robot activated in round `t`, then `x` keeps its position:
`iaPos` at `t + 1` equals `iaPos` at `t` for `x`. -/
theorem ia_pos_idle {k n : ℕ} (hk : 0 < k) (S : Fin k → ZMod n) (lab : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) (t : ℕ) (x : Fin k) (hx : iaAct k hk σ t ≠ x) :
    iaPos S lab σ (t + 1) x = iaPos S lab σ t x := by
  simp only [iaPos, ia_cnt_succ hk σ t x, hx, ite_false, add_zero]

/-- After round `t`, the activated robot `iaAct k hk σ t` is at `iaW` of one more than its
activation count before the round, with the block flag `lab (iaAct k hk σ t) == 1`: robots
of the `1`-block use `true`, all other robots use `false`. -/
theorem ia_pos_act {k n : ℕ} (hk : 0 < k) (S : Fin k → ZMod n) (lab : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) (t : ℕ) :
    iaPos S lab σ (t + 1) (iaAct k hk σ t) =
      iaW (iaCnt σ t (iaAct k hk σ t) + 1) (lab (iaAct k hk σ t) == 1) := by
  simp only [iaPos, ia_cnt_succ hk σ t, ite_true]
  simp

/-- Successor in the activation count flips the two-node position given by `iaW`: when
`(a % 2 == 1) = b` holds, `iaW a b` is `0` and `iaW (a + 1) b` is `4`; otherwise `iaW a b`
is `4` and `iaW (a + 1) b` is `0`. -/
theorem ia_W_flip {n : ℕ} (a : ℕ) (b : Bool) :
    (iaW (a + 1) b : ZMod n) = if (a % 2 == 1) = b then 4 else 0 := by
  unfold iaW
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have h' : (a + 1) % 2 = 1 := by omega
    cases b <;> simp [h, h']
  · have h' : (a + 1) % 2 = 0 := by omega
    cases b <;> simp [h, h']

/-- The node given by `iaW a b` is always one of the two nodes `0` or `4`, for every activation
count `a` and every block flag `b`. -/
theorem ia_W_mem {n : ℕ} (a : ℕ) (b : Bool) : (iaW a b : ZMod n) = 0 ∨ (iaW a b : ZMod n) = 4 := by
  unfold iaW
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The invariant of the two-node phase.** The robot with label `0` has `false` block flag
and activation count `a`, the robot with label `1` has `true` flag and count `b`, and the
robot with label `2` has `false` flag and count `c`. Under `h04 : (0 : ZMod n) ≠ 4` and the
count bounds `hab : b ≤ a`, `hbc : c ≤ b` and `hca : a ≤ c + 1` (so the counts differ by at
most one), the three are never all on one node: `iaW a false`, `iaW b true` and `iaW c false`
are not all equal. -/
theorem ia_three {n : ℕ} (h04 : (0 : ZMod n) ≠ 4) (a b c : ℕ) (hab : b ≤ a) (hbc : c ≤ b)
    (hca : a ≤ c + 1) :
    ¬ ((iaW a false : ZMod n) = iaW b true ∧ (iaW b true : ZMod n) = iaW c false) := by
  rintro ⟨h1, h2⟩
  unfold iaW at h1 h2
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    simp [ha, hb, hc, h04, h04.symm] at h1 h2 <;> omega

/-- Three nodes `u`, `v` and `w` each lie in `{0, 4}` (hypotheses `hu`, `hv`, `hw`), and
`hne` says they are not all equal. Then both nodes occur: one of `u, v, w` is `0` and one
of them is `4`. -/
theorem ia_two_of {n : ℕ} (h04 : (0 : ZMod n) ≠ 4) (u v w : ZMod n) (hu : u = 0 ∨ u = 4)
    (hv : v = 0 ∨ v = 4) (hw : w = 0 ∨ w = 4) (hne : ¬ (u = v ∧ v = w)) :
    (u = 0 ∨ v = 0 ∨ w = 0) ∧ (u = 4 ∨ v = 4 ∨ w = 4) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp_all

/-- The five-ring tower start with `InAdjIn` moves never gathers. The axes have no multiplicity
detection (`hm`), the sequential scheduler (`hs`) and round-robin order (`ho`); the instance
`w` has five nodes (`h5`) and starts (`hn`) only on `0`, `1` or `3`, with at least two robots
on `0` and at least one robot each on `1` and `3`. The program `alg` answers the listed
views as in `h3`, `h1`, `h2`, `hE1`, `hE2`, `hIs`, `hceIn` and `hadjIn` (for example `h1` sends
the view `{0, 1, 3}` backward and `hadjIn` sends `{0, 1}` forward or `{0, 4}` backward).
The conclusion exhibits an execution of `axes`, `w` and `alg` whose positions never gather. -/
theorem fiveTower_moveA_endAway_InAdjIn
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceIn : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd))
    (hadjIn : (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 4 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  -- h3, h2, hE1 and hIs are not needed: the run never meets those views.
  have _unused := And.intro h3 (And.intro h2 (And.intro hE1 hIs))
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  generalize hS : w.start alg.robots = S at hall hr hi0 hb1 hc3
  obtain ⟨n01, n03, n04, n13, n14, n34⟩ := ia_f_ne w.n h5
  have hk : 0 < alg.robots := lt_of_le_of_lt (Nat.zero_le _) r.isLt
  -- labels
  have hlab : ∀ x, (x = r ∧ iaLab r S x = 0) ∨ (S x = 1 ∧ iaLab r S x = 1) ∨
      (S x = 3 ∧ iaLab r S x = 2) ∨ (S x = 0 ∧ iaLab r S x = 3) := by
    intro x
    unfold iaLab
    by_cases h0 : x = r
    · exact Or.inl ⟨h0, ite_eq_left h0⟩
    · rw [ite_eq_right h0]
      by_cases h1' : S x = 1
      · exact Or.inr (Or.inl ⟨h1', ite_eq_left h1'⟩)
      · rw [ite_eq_right h1']
        by_cases h3' : S x = 3
        · exact Or.inr (Or.inr (Or.inl ⟨h3', ite_eq_left h3'⟩))
        · rw [ite_eq_right h3']
          rcases hall x with h | h | h
          · exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))
          · exact absurd h h1'
          · exact absurd h h3'
  have hb1r : b1 ≠ r := fun h => n01 (by rw [← hr, ← hb1, h])
  have hc3r : c3 ≠ r := fun h => n03 (by rw [← hr, ← hc3, h])
  have hi0r : i0 ≠ r := fun h => hri h.symm
  have lr : iaLab r S r = 0 := by simp [iaLab]
  have lb : iaLab r S b1 = 1 := by simp [iaLab, hb1r, hb1]
  have lc : iaLab r S c3 = 2 := by simp [iaLab, hc3r, hc3, n13.symm]
  have li : iaLab r S i0 = 3 := by simp [iaLab, hi0r, hi0, n01, n03]
  have l1 : ∀ x, iaLab r S x = 1 → S x = 1 := by
    intro x hx
    rcases hlab x with ⟨_, h⟩ | ⟨h', _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact h' | omega
  have l2 : ∀ x, iaLab r S x = 2 → S x = 3 := by
    intro x hx
    rcases hlab x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h', _⟩ | ⟨_, h⟩ <;> first | exact h' | omega
  have l3 : ∀ x, iaLab r S x = 3 → S x = 0 := by
    intro x hx
    rcases hlab x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h', _⟩ <;> first | exact h' | omega
  have l0 : ∀ x, iaLab r S x = 0 → x = r := by
    intro x hx
    rcases hlab x with ⟨h', _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact h' | omega
  have lle : ∀ x, iaLab r S x ≤ 3 := by
    intro x
    rcases hlab x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  -- the order
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Tuple.sort (iaLab r S) := ⟨_, rfl⟩
  have hmono : Monotone (iaLab r S ∘ σ) := by
    rw [hσ]
    exact Tuple.monotone_sort _
  have hidx : ∀ x y, iaLab r S x < iaLab r S y → (σ.symm x).val < (σ.symm y).val := by
    intro x y h
    have := hmono.reflect_lt (a := σ.symm x) (b := σ.symm y) (by simpa using h)
    exact this
  have hle : ∀ (i : Fin alg.robots) x, i ≤ σ.symm x → iaLab r S (σ i) ≤ iaLab r S x := by
    intro i x h
    have := hmono h
    simpa using this
  have hr0 : σ.symm r = ⟨0, hk⟩ := by
    have h := hle ⟨0, hk⟩ r (by rw [Fin.le_def]; exact Nat.zero_le _)
    rw [lr] at h
    have := l0 (σ ⟨0, hk⟩) (by omega)
    exact (Equiv.symm_apply_eq σ).2 this.symm
  have hrb : (σ.symm r).val < (σ.symm b1).val := hidx _ _ (by omega)
  have hbc : (σ.symm b1).val < (σ.symm c3).val := hidx _ _ (by omega)
  -- the run
  let P : ℕ → Fin alg.robots → ZMod w.n := iaPos S (iaLab r S) σ
  have hsymm_act : ∀ t, (σ.symm (iaAct alg.robots hk σ t)).val = t % alg.robots := by
    intro t
    simp [iaAct]
  -- first epoch
  have hP_lt : ∀ t, t < alg.robots → ∀ x, P t x =
      if (σ.symm x).val < t then (if iaLab r S x = 1 then 0 else 4) else S x := by
    intro t ht x
    simp only [P, iaPos, iaCnt, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, zero_add]
    by_cases h : (σ.symm x).val < t
    · by_cases hl : iaLab r S x = 1 <;> simp [h, hl, iaW]
    · simp [h]
  have hcnt_act_lt : ∀ t, t < alg.robots → iaCnt σ t (iaAct alg.robots hk σ t) = 0 := by
    intro t ht
    simp only [iaCnt, Nat.div_eq_of_lt ht, hsymm_act, lt_irrefl, ite_false, zero_add]
  have hnext_lt : ∀ t, t < alg.robots → P (t + 1) (iaAct alg.robots hk σ t) =
      if iaLab r S (iaAct alg.robots hk σ t) = 1 then 0 else 4 := by
    intro t ht
    show iaPos S (iaLab r S) σ (t + 1) (iaAct alg.robots hk σ t) = _
    rw [ia_pos_act hk, hcnt_act_lt t ht]
    by_cases hl : iaLab r S (iaAct alg.robots hk σ t) = 1 <;> simp [hl, iaW]
  -- later epochs: positions on {0, 4}
  have hcnt_pos : ∀ t, alg.robots ≤ t → ∀ x, iaCnt σ t x ≠ 0 := by
    intro t ht x
    have := Nat.div_pos ht hk
    unfold iaCnt
    omega
  have hP_ge : ∀ t, alg.robots ≤ t → ∀ x, P t x = iaW (iaCnt σ t x) (iaLab r S x == 1) := by
    intro t ht x
    simp only [P, iaPos, ite_eq_right (hcnt_pos t ht x)]
  have hthree : ∀ t, alg.robots ≤ t → ¬ (P t r = P t b1 ∧ P t b1 = P t c3) := by
    intro t ht
    rw [hP_ge t ht, hP_ge t ht, hP_ge t ht, lr, lb, lc]
    apply ia_three n04
    · unfold iaCnt; split_ifs <;> omega
    · unfold iaCnt; split_ifs <;> omega
    · unfold iaCnt; split_ifs <;> omega
  have hboth : ∀ t, alg.robots ≤ t → ∀ x, (x = 0 ∨ x = 4) ↔ ∃ i, P t i = x := by
    intro t ht x
    have hmem : ∀ i, P t i = 0 ∨ P t i = 4 := fun i => by rw [hP_ge t ht]; exact ia_W_mem _ _
    obtain ⟨h0, h4⟩ := ia_two_of n04 _ _ _ (hmem r) (hmem b1) (hmem c3) (hthree t ht)
    constructor
    · rintro (rfl | rfl)
      · rcases h0 with h | h | h
        exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
      · rcases h4 with h | h | h
        exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
    · rintro ⟨i, rfl⟩
      exact hmem i
  -- one step
  have hstep : ∀ t, ∃ o, dest .none alg (P t) o (iaAct alg.robots hk σ t) = P (t + 1) (iaAct alg.robots hk σ t) := by
    intro t
    rcases Nat.lt_or_ge t alg.robots with ht | ht
    · rw [hnext_lt t ht]
      have hj : (σ.symm (iaAct alg.robots hk σ t)).val = t := by rw [hsymm_act, Nat.mod_eq_of_lt ht]
      have hbefore : ∀ x, iaLab r S x < iaLab r S (iaAct alg.robots hk σ t) → (σ.symm x).val < t := by
        intro x hx
        rw [← hj]
        exact hidx _ _ hx
      have hafter : ∀ x, t ≤ (σ.symm x).val → iaLab r S (iaAct alg.robots hk σ t) ≤ iaLab r S x := by
        intro x hx
        have h := hle ⟨t, ht⟩ x (by rw [Fin.le_def]; exact hx)
        have e : σ ⟨t, ht⟩ = iaAct alg.robots hk σ t := by
          simp only [iaAct, Nat.mod_eq_of_lt ht]
        rwa [e] at h
      have hPj : P t (iaAct alg.robots hk σ t) = S (iaAct alg.robots hk σ t) := by
        rw [hP_lt t ht, ite_eq_right (by omega)]
      have hrt : t ≠ 0 → P t r = 4 := by
        intro h0
        rw [hP_lt t ht, ite_eq_left (by rw [hr0]; simp; omega), lr]
        simp
      have hlate : ∀ x, iaLab r S (iaAct alg.robots hk σ t) < iaLab r S x → P t x = S x := by
        intro x hx
        rw [hP_lt t ht, ite_eq_right]
        intro h
        have := hle ⟨(σ.symm x).val, (σ.symm x).isLt⟩ (iaAct alg.robots hk σ t)
          (by rw [Fin.le_def, hj]; exact le_of_lt h)
        simp only [Fin.eta, Equiv.apply_symm_apply] at this
        omega
      have hact_ne : t ≠ 0 → iaAct alg.robots hk σ t ≠ r := by
        intro h0 h
        have := hj
        rw [h, hr0] at this
        exact h0 this.symm
      have hmem : ∀ x, P t x = 0 ∨ P t x = 4 ∨ (t ≤ (σ.symm x).val ∧ P t x = S x) := by
        intro x
        rw [hP_lt t ht]
        by_cases h : (σ.symm x).val < t
        · rw [ite_eq_left h]
          by_cases hl : iaLab r S x = 1
          · exact Or.inl (ite_eq_left hl)
          · exact Or.inr (Or.inl (ite_eq_right hl))
        · rw [ite_eq_right h]
          exact Or.inr (Or.inr ⟨by omega, rfl⟩)
      rcases hlab (iaAct alg.robots hk σ t) with ⟨hjr, hl⟩ | ⟨hSj, hl⟩ | ⟨hSj, hl⟩ | ⟨hSj, hl⟩
      · -- round 0: r moves 0 → 4
        have ht0 : t = 0 := by
          by_contra h0
          exact hact_ne h0 hjr
        subst ht0
        rw [hl, ite_eq_right (by omega)]
        have hPS : P 0 = S := by
          funext x
          rw [hP_lt 0 hk]
          simp
        rw [hPS, hjr]
        have hP0 : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, S j = x := by
          intro x
          constructor
          · rintro (rfl | rfl | rfl)
            exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
          · rintro ⟨j, rfl⟩
            exact hall j
        obtain ⟨v, d⟩ := ia_f_start w.n h5
        exact ⟨true, (tower5_dest_of alg S _ hP0 r 0 hr true _ v _ h1).trans d⟩
      · -- the 1-block moves 1 → 0 on 3, 4, 0, 1
        rw [hl, ite_eq_left rfl]
        have ht0 : t ≠ 0 := fun h0 => by
          subst h0
          have e : iaAct alg.robots hk σ 0 = r := by
            have := hr0
            rw [Equiv.symm_apply_eq] at this
            simp only [iaAct, Nat.zero_mod]
            exact this.symm
          rw [e, lr] at hl
          omega
        have hP : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) ↔ ∃ i, P t i = x := by
          intro x
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨i0, (hlate i0 (by omega)).trans hi0⟩
            · exact ⟨iaAct alg.robots hk σ t, hPj.trans hSj⟩
            · exact ⟨c3, (hlate c3 (by omega)).trans hc3⟩
            · exact ⟨r, hrt ht0⟩
          · rintro ⟨i, rfl⟩
            rcases hmem i with h | h | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
            · rw [h]
              rcases hall i with h' | h' | h'
              · exact Or.inl h'
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inl h'))
        obtain ⟨v, d⟩ := ia_f_one w.n h5
        exact ⟨true, (tower5_dest_of alg (P t) _ hP (iaAct alg.robots hk σ t) 1 (hPj.trans hSj) true _ v _ hE2).trans d⟩
      · -- the 3-block moves 3 → 4 on 3, 4, 0
        rw [hl, ite_eq_right (by omega)]
        have ht0 : t ≠ 0 := fun h0 => by
          subst h0
          have e : iaAct alg.robots hk σ 0 = r := by
            have := hr0
            rw [Equiv.symm_apply_eq] at this
            simp only [iaAct, Nat.zero_mod]
            exact this.symm
          rw [e, lr] at hl
          omega
        have hP : ∀ x, (x = 0 ∨ x = 3 ∨ x = 4) ↔ ∃ i, P t i = x := by
          intro x
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨i0, (hlate i0 (by omega)).trans hi0⟩
            · exact ⟨iaAct alg.robots hk σ t, hPj.trans hSj⟩
            · exact ⟨r, hrt ht0⟩
          · rintro ⟨i, rfl⟩
            rcases hmem i with h | h | ⟨hti, h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · rw [h]
              have := hafter i hti
              rw [hl] at this
              rcases hlab i with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨h'', _⟩ | ⟨h'', _⟩
              · omega
              · omega
              · exact Or.inr (Or.inl h'')
              · exact Or.inl h''
        obtain ⟨vt, vf, dt, df⟩ := ia_f_three w.n h5
        rcases hceIn with hmv | hmv
        · exact ⟨true, (tower5_dest_of alg (P t) _ hP (iaAct alg.robots hk σ t) 3 (hPj.trans hSj) true _ vt _ hmv).trans dt⟩
        · exact ⟨false, (tower5_dest_of alg (P t) _ hP (iaAct alg.robots hk σ t) 3 (hPj.trans hSj) false _ vf _ hmv).trans df⟩
      · -- the remaining 0-block moves 0 → 4 on 4, 0
        rw [hl, ite_eq_right (by omega)]
        have ht0 : t ≠ 0 := fun h0 => by
          subst h0
          have e : iaAct alg.robots hk σ 0 = r := by
            have := hr0
            rw [Equiv.symm_apply_eq] at this
            simp only [iaAct, Nat.zero_mod]
            exact this.symm
          rw [e, lr] at hl
          omega
        have hP : ∀ x, (x = 0 ∨ x = 4) ↔ ∃ i, P t i = x := by
          intro x
          constructor
          · rintro (rfl | rfl)
            · exact ⟨iaAct alg.robots hk σ t, hPj.trans hSj⟩
            · exact ⟨r, hrt ht0⟩
          · rintro ⟨i, rfl⟩
            rcases hmem i with h | h | ⟨hti, h⟩
            · exact Or.inl h
            · exact Or.inr h
            · rw [h]
              have := hafter i hti
              rw [hl] at this
              exact Or.inl (l3 i (by have := lle i; omega))
        exact (ia_adj alg h5 hadjIn (P t) hP (iaAct alg.robots hk σ t)).1 (hPj.trans hSj)
    · -- later epochs: cross to the other node
      have hP := hboth t ht
      have hnext : P (t + 1) (iaAct alg.robots hk σ t) =
          if (iaCnt σ t (iaAct alg.robots hk σ t) % 2 == 1) = (iaLab r S (iaAct alg.robots hk σ t) == 1) then 4 else 0 := by
        simp only [P]
        rw [ia_pos_act hk, ia_W_flip]
      have hcur := hP_ge t ht (iaAct alg.robots hk σ t)
      unfold iaW at hcur
      rw [hnext]
      split_ifs at hcur ⊢ with hc
      · exact (ia_adj alg h5 hadjIn (P t) hP (iaAct alg.robots hk σ t)).1 hcur
      · exact (ia_adj alg h5 hadjIn (P t) hP (iaAct alg.robots hk σ t)).2 hcur
  -- never gathered
  have hng : ∀ t, ¬ Gathered (P t) := by
    intro t hg
    rcases Nat.lt_or_ge t alg.robots with ht | ht
    · rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0
        have e1 : P 0 r = 0 := by rw [hP_lt 0 hk]; simpa using hr
        have e2 : P 0 b1 = 1 := by rw [hP_lt 0 hk]; simpa using hb1
        exact n01 (e1.symm.trans ((hg r b1).trans e2))
      · have e1 : P t r = 4 := by
          rw [hP_lt t ht, ite_eq_left (by rw [hr0]; exact h0), lr]
          simp
        have e2 : P t b1 = 0 ∨ P t b1 = 1 := by
          rw [hP_lt t ht, lb]
          by_cases h : (σ.symm b1).val < t
          · left; simp [h]
          · right; simp [h, hb1]
        rcases e2 with e2 | e2
        · exact n04 (e2.symm.trans ((hg b1 r).trans e1))
        · exact n14 (e2.symm.trans ((hg b1 r).trans e1))
    · exact hthree t ht ⟨hg r b1, hg b1 c3⟩
  refine ⟨⟨P, iaSched alg.robots hk σ,
    fun t j => if h : ∃ o, dest .none alg (P t) o j = P (t + 1) j then Classical.choose h
      else true, ?_, ?_, ?_, iaSched_allows axes hs ho _ hk σ⟩, not_gathers_of_forall hng⟩
  · rw [hS]
    funext x
    show iaPos S (iaLab r S) σ 0 x = S x
    simp [iaPos, iaCnt]
  · intro t j hj
    simp only [iaSched, Set.mem_singleton_iff] at hj
    subst hj
    have h := hstep t
    rw [hm, dite_eq_left h]
    exact (Classical.choose_spec h).symm
  · intro t j hj
    simp only [iaSched, Set.mem_singleton_iff] at hj
    exact ia_pos_idle hk S _ σ t j (Ne.symm hj)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
