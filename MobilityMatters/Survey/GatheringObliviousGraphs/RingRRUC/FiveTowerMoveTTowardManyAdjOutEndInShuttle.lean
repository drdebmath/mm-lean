module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiM4
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiW1t
public import Mathlib.Data.Fin.Tuple.Sort
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiCnt2

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out, ends step in: case Shuttle (mid view stays, two-adjacent robots step toward the partner)

Piece of hub task 2434 (`RingRRUC.fiveTower_moveT_towardManyAdjOutEndIn`, via 1540, 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).  Two-node view `{0,1}` (mirror `{0,4}`): `fwd` steps onto the other node, `bwd` steps away.

Case (on top of #2434's: far robots never step toward the hole, `move {0,1,2} = fwd`, `move {0,3,4} = bwd`): the middle robot of three consecutive nodes stays and a robot of a two-node configuration on adjacent nodes steps onto the other node (`move {0,1} = fwd`).  Search (`ownscratch/lane1/t1540/t4.py`, k ≤ 7) wins with order pattern `01033` for every start; the run reaches two adjacent occupied nodes, after which every activated robot crosses to the other node: a robot's side after `m` activations is its side then flipped `m` times, so with one fixed round-robin order the configuration is gathered only if the flipped prefix pattern is constant; the adversary's choices in round 1 (where `V3` is sent: trace sends the first robot on `3` to `2`) make both nodes occupied at every time.  Trace: `python3 ownscratch/lane1/t1540/tr2.py "{13:0,11:0,9:0,3:1,12:-1,1:1,8:-1}" any 2,1,2 3,1,2 2,2,2 3,1,3`.  Find a closed form (positions as a function of activation counts, as in `RingRRUC/FiveTowerMoveTTowardManyAdjOutEndOut.lean`, case Cross) and check it for every team; if one closed form does not cover every team, split further by start counts with an explicit adversary per case.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInShuttle` | PROVED |

Proof (hub task 2820).  The adversary of the sibling case Freeze, then crossing for ever.  The
round-robin order puts the robots on `3` first, then those on `1`, then those on `0`
(`Tuple.sort` of that key).  The first robot on `3` sees `V3` and is sent to `4`; each later
robot on `3` sees `M4` (orientation `true`) and steps to `4`; each robot on `1` sees the end view
`{0,3,4}` (orientation `true`) and steps in, onto `0`; each robot on `0` then sees `{0,1}`
(orientation `false`, the two nodes `{4,0}`) and crosses to `4`.  From then on every robot is on
`0` or `4` and the activated robot crosses (a robot on `0` with orientation `false`, a robot on
`4` with orientation `true`, both see `{0,1}`, and `move {0,1} = fwd`).  Closed form
(`ftes_pos`): after `a ≥ 1` activations a robot is on `0` when `a + e` is even and on `4`
otherwise, with `e = 1` for a robot that started on `1` and `e = 0` otherwise.  Since the first
robots on `3`, `1` and `0` are activated in this order, their activation counts `α ≥ β ≥ γ ≥ α - 1`
never put the three on one node (`ftes_three`), so both nodes stay occupied and the run is never
gathered.  This uses only `V3 ≠ stay`, `M4 = fwd`, `{0,3,4} = bwd` and `{0,1} = fwd`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views of two, three and four occupied nodes -/

theorem ftes_dest {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (j : Fin alg.robots) :
    dest .none alg c o j = c j + sign o * (alg.move n (view .none c (c j) o)).delta := rfl

/-- `M4` seen from `3` in `{0,1,3,4}`, orientation `true`. -/
theorem ftes_m4 :
    (fun z : ZMod 5 => if ((3 : ZMod 5) + sign true * z = 0 ∨ (3 : ZMod 5) + sign true * z = 1 ∨
      (3 : ZMod 5) + sign true * z = 3 ∨ (3 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  five_m4_view_true

/-- The view from node `1` with orientation `true` over the occupied nodes `{0, 1, 4}`: in frame coordinates `z`, the occupied positions are exactly `z = 0`, `z = 3` and `z = 4` (since `1 + 3 = 4` and `1 + 4 = 0` in `ZMod 5`). -/
theorem ftes_w1t :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign true * z = 0 ∨ (1 : ZMod 5) + sign true * z = 1 ∨
      (1 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  five_w1t_view_true

/-- With no multiplicity detection (`cap .none`), the capped count of robots at `y` is `1` when every robot is on `a` or `b` and both `a` and `b` are occupied, provided `y = a` or `y = b`, and `0` otherwise. -/
theorem ftes_cnt2 {n k : ℕ} (c : Fin k → ZMod n) (a b : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b) (ha : ∃ j, c j = a) (hb : ∃ j, c j = b) (y : ZMod n) :
    cap .none (count c y) = if (y = a ∨ y = b) then 1 else 0 :=
  Shared.FteiCnt2.cap_count_two_nodes c a b hall ha hb y

/-- The view from node `p` with orientation `o` when every robot is on `a` or `b` and both nodes are occupied: a frame position `z` is reported occupied exactly when `p + sign o * z` is `a` or `b`. -/
theorem ftes_view2 {n k : ℕ} (c : Fin k → ZMod n) (a b : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b) (ha : ∃ j, c j = a) (hb : ∃ j, c j = b)
    (p : ZMod n) (o : Bool) :
    view .none c p o = fun z => if (p + sign o * z = a ∨ p + sign o * z = b) then 1 else 0 :=
  funext fun _ => ftes_cnt2 c a b hall ha hb _

/-- The two-node view seen from `0` in `{0,4}`, orientation `false`. -/
theorem ftes_u0f :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign false * z = 0 ∨
      (0 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- The two-node view seen from `4` in `{0,4}`, orientation `true`. -/
theorem ftes_u4t :
    (fun z : ZMod 5 => if ((4 : ZMod 5) + sign true * z = 0 ∨
      (4 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-! ## The closed form: positions as a function of the activation counts -/

/-- `(t + 1) / k` and `(t + 1) % k` from `t / k` and `t % k`. -/
theorem ftes_divmod {k : ℕ} (hk : 0 < k) (t : ℕ) :
    ((t + 1) / k = t / k ∧ (t + 1) % k = t % k + 1) ∨
      ((t + 1) / k = t / k + 1 ∧ (t + 1) % k = 0 ∧ t % k + 1 = k) := by
  have hd := Nat.div_add_mod t k
  have hm := Nat.mod_lt t hk
  by_cases h : t % k + 1 < k
  · left
    have e : t + 1 = (t % k + 1) + k * (t / k) := by omega
    rw [e, Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h,
      Nat.mod_eq_of_lt h]
    omega
  · right
    have e : t + 1 = k * (t / k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.mul_div_cancel_left _ hk, Nat.mul_mod_right]
    omega

/-- The number of activations of robot `j` before step `t` under the round-robin order `π`
(robot `π i` is activated at the steps `t` with `t % k = i`). -/
def ftes_act {k : ℕ} (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + if (π.symm j).val < t % k then 1 else 0

/-- Stepping from `t` to `t + 1` increases the activation count `ftes_act π · j` by `1` exactly when robot `j` is the robot activated at `t`, i.e. when `(π.symm j).val = t % k`; otherwise the count is unchanged. The hypothesis `hk : 0 < k` makes the modular indexing valid. -/
theorem ftes_act_succ {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (t : ℕ) (j : Fin k) :
    ftes_act π (t + 1) j = ftes_act π t j + if (π.symm j).val = t % k then 1 else 0 := by
  unfold ftes_act
  have hm := Nat.mod_lt t hk
  have hj := (π.symm j).isLt
  rcases ftes_divmod hk t with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2] <;> split_ifs <;> omega

/-- The node of a robot that started on `x` (with `e = 1` for a start on `1`, else `0`) after
`a` activations: its start node if `a = 0`; afterwards `0` or `4` by the parity of `a + e`. -/
def ftes_f {n : ℕ} (x : ZMod n) (e a : ℕ) : ZMod n :=
  if a = 0 then x else if (a + e) % 2 = 0 then 0 else 4

/-- The positions at step `t`. -/
def ftes_pos {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ZMod n :=
  ftes_f (s j) (if s j = 1 then 1 else 0) (ftes_act π t j)

/-- For `a ≠ 0`, one further activation swaps the closed-form node `ftes_f x e a` between `0` and `4`: it is `4` if it was `0`, and `0` otherwise. -/
theorem ftes_flip (x : ZMod 5) (e a : ℕ) (ha : a ≠ 0) :
    ftes_f x e (a + 1) = if ftes_f x e a = 0 then 4 else 0 := by
  unfold ftes_f
  rw [if_neg ha, if_neg (Nat.succ_ne_zero a)]
  by_cases h : (a + e) % 2 = 0
  · rw [if_pos h, if_neg (by omega), if_pos rfl]
  · rw [if_neg h, if_pos (by omega), if_neg (by decide)]

/-- For `a ≠ 0`, the closed-form node `ftes_f x e a` lies in `{0, 4}`: after at least one activation the robot is on `0` when `a + e` is even and on `4` otherwise. -/
theorem ftes_range (x : ZMod 5) (e a : ℕ) (ha : a ≠ 0) :
    ftes_f x e a = 0 ∨ ftes_f x e a = 4 := by
  unfold ftes_f
  rw [if_neg ha]
  split_ifs
  · left; rfl
  · right; rfl

/-- Robots that started on `3`, `1` and `0`, activated in this order, are never all on one
node. -/
theorem ftes_three (α β γ : ℕ) (h1 : β ≤ α) (h2 : γ ≤ β) (h3 : α ≤ γ + 1)
    (e1 : ftes_f (3 : ZMod 5) 0 α = ftes_f 1 1 β) (e2 : ftes_f (1 : ZMod 5) 1 β = ftes_f 0 0 γ) :
    False := by
  unfold ftes_f at e1 e2
  split_ifs at e1 e2 <;> first | omega | exact absurd e1 (by decide) | exact absurd e2 (by decide)

/-- The place of a robot in the order: robots on `3` first, then on `1`, then on `0`. -/
def ftes_key {n k : ℕ} (s : Fin k → ZMod n) (j : Fin k) : ℕ :=
  if s j = 3 then 0 else if s j = 1 then 1 else 2

/-- The orientation given to a robot on `p` at step `t`. -/
def ftes_o {n : ℕ} (o0 : Bool) (t : ℕ) (p : ZMod n) : Bool :=
  if p = 3 then (if t = 0 then o0 else true) else if p = 0 then false else true

/-- At step `0` no robot has been activated yet, so the closed form `ftes_pos s π 0 j` is the starting node `s j`. -/
theorem ftes_pos_zero {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (j : Fin k) :
    ftes_pos s π 0 j = s j := by
  unfold ftes_pos ftes_act ftes_f
  rw [Nat.zero_div, Nat.zero_mod, if_neg (Nat.not_lt_zero _)]
  rfl

/-- If robot `j` is not the robot activated at step `t` (hypothesis `hj`), then its closed-form position is unchanged from step `t` to step `t + 1`. -/
theorem ftes_idle {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (hk : 0 < k)
    (t : ℕ) (j : Fin k) (hj : j ≠ π ⟨t % k, Nat.mod_lt _ hk⟩) :
    ftes_pos s π (t + 1) j = ftes_pos s π t j := by
  have hne : (π.symm j).val ≠ t % k := by
    intro h
    apply hj
    have e : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = π.symm j := Fin.ext h.symm
    rw [e, Equiv.apply_symm_apply]
  unfold ftes_pos
  rw [ftes_act_succ π hk, if_neg hne, Nat.add_zero]

/-- When `ftes_key s ∘ π` is monotone, a smaller key means an earlier place in the round-robin order: if `ftes_key s x < ftes_key s y`, then `(π.symm x).val < (π.symm y).val`. -/
theorem ftes_lt {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (hmono : Monotone (ftes_key s ∘ π)) (x y : Fin k) (h : ftes_key s x < ftes_key s y) :
    (π.symm x).val < (π.symm y).val := by
  have : π.symm x < π.symm y := not_le.mp fun hba => by
    have := hmono hba
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    omega
  exact this

/-- The run is never gathered: the first robots on `3`, `1` and `0` are never on one node. -/
theorem ftes_apart {n k : ℕ} (h5 : n = 5) (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (hmono : Monotone (ftes_key s ∘ π)) (C j1 j0 : Fin k) (hC : s C = 3) (hj1 : s j1 = 1)
    (hj0 : s j0 = 0) (t : ℕ) : ∃ x y, ftes_pos s π t x ≠ ftes_pos s π t y := by
  subst h5
  have k3 : ftes_key s C = 0 := by unfold ftes_key; rw [hC]; decide
  have k1 : ftes_key s j1 = 1 := by unfold ftes_key; rw [hj1]; decide
  have k0 : ftes_key s j0 = 2 := by unfold ftes_key; rw [hj0]; decide
  have l1 := ftes_lt s π hmono C j1 (by omega)
  have l2 := ftes_lt s π hmono j1 j0 (by omega)
  by_contra hne
  push_neg at hne
  have e1 := hne C j1
  have e2 := hne j1 j0
  unfold ftes_pos ftes_act at e1 e2
  rw [hC, hj1] at e1
  rw [hj1, hj0] at e2
  rw [if_neg (show (3 : ZMod 5) ≠ 1 by decide), if_pos (rfl : (1 : ZMod 5) = 1)] at e1
  rw [if_neg (show (0 : ZMod 5) ≠ 1 by decide), if_pos (rfl : (1 : ZMod 5) = 1)] at e2
  exact ftes_three _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) e1 e2

/-- Every step of the run follows the rule (the step of the robot activated at `t`). -/
theorem ftes_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (s : Fin alg.robots → ZMod n)
    (π : Equiv.Perm (Fin alg.robots))
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1)
    (hc3 : ∃ j, s j = 3)
    (hmono : Monotone (ftes_key s ∘ π))
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hA4 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hb34 : alg.move n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hT : alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd) :
    ∃ o : ℕ → Fin alg.robots → Bool, ∀ (t : ℕ) (i : Fin alg.robots),
      i.val = t % alg.robots →
      ftes_pos s π (t + 1) (π i) = dest .none alg (ftes_pos s π t) (o t (π i)) (π i) := by
  subst h5
  obtain ⟨j0, hj0⟩ := h0
  obtain ⟨j1, hj1⟩ := h1
  obtain ⟨C, hC⟩ := hc3
  have hkp : 0 < alg.robots := Fin.pos C
  have k3 : ftes_key s C = 0 := by unfold ftes_key; rw [hC]; decide
  have k1 : ftes_key s j1 = 1 := by unfold ftes_key; rw [hj1]; decide
  have k0 : ftes_key s j0 = 2 := by unfold ftes_key; rw [hj0]; decide
  have hk : ∀ j, (ftes_key s j = 0 ∧ s j = 3) ∨ (ftes_key s j = 1 ∧ s j = 1) ∨
      (ftes_key s j = 2 ∧ s j = 0) := by
    intro j
    unfold ftes_key
    rcases hall j with h | h | h <;> rw [h] <;> decide
  have hlt : ∀ a b : Fin alg.robots, ftes_key s (π a) < ftes_key s (π b) → a < b :=
    fun a b h => not_le.mp fun hba => absurd (hmono hba) (not_le.mpr h)
  have hbefore : ∀ j i, ftes_key s j < ftes_key s (π i) → (π.symm j).val < i.val :=
    fun j i h => hlt _ _ (by rw [Equiv.apply_symm_apply]; exact h)
  have hafter : ∀ j i, ftes_key s (π i) < ftes_key s j → i.val < (π.symm j).val :=
    fun j i h => hlt _ _ (by rw [Equiv.apply_symm_apply]; exact h)
  have hrange : ∀ t j, ftes_pos s π t j = s j ∨ ftes_pos s π t j = 0 ∨
      ftes_pos s π t j = 4 := by
    intro t j
    unfold ftes_pos ftes_f
    split_ifs <;> simp
  have hv0 := view_eq_ite_three s 0 1 3 hall ⟨j0, hj0⟩ ⟨j1, hj1⟩ ⟨C, hC⟩
  obtain ⟨o0, hd0⟩ : ∃ o0 : Bool, ∀ j, s j = 3 → dest .none alg s o0 j = 4 := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · refine ⟨true, fun j hj => ?_⟩
      rw [ftes_dest, hj, hv0, tower5_v3_true, hmv]
      decide
    · refine ⟨false, fun j hj => ?_⟩
      rw [ftes_dest, hj, hv0, tower5_v3_false, hmv]
      decide
  refine ⟨fun t j => ftes_o o0 t (ftes_pos s π t j), fun t i hiv => ?_⟩
  show ftes_pos s π (t + 1) (π i) =
    dest .none alg (ftes_pos s π t) (ftes_o o0 t (ftes_pos s π t (π i))) (π i)
  have hsi : π.symm (π i) = i := Equiv.symm_apply_apply π i
  have hai : ftes_act π t (π i) = t / alg.robots := by
    unfold ftes_act
    rw [hsi, if_neg (by omega), Nat.add_zero]
  have hai1 : ftes_act π (t + 1) (π i) = t / alg.robots + 1 := by
    rw [ftes_act_succ π hkp, hsi, if_pos hiv, hai]
  by_cases hq : t / alg.robots = 0
  · -- the first round
    have hmodt : t % alg.robots = t := by
      have := Nat.div_add_mod t alg.robots
      rw [hq, Nat.mul_zero, Nat.zero_add] at this
      exact this
    have hit : i.val = t := by rw [hiv, hmodt]
    have actv : ∀ j, ftes_act π t j = if (π.symm j).val < t then 1 else 0 := by
      intro j
      unfold ftes_act
      rw [hq, hmodt, Nat.zero_add]
    have pact : ∀ j, (π.symm j).val < t →
        ftes_pos s π t j = ftes_f (s j) (if s j = 1 then 1 else 0) 1 := by
      intro j h
      unfold ftes_pos
      rw [actv, if_pos h]
    have pnot : ∀ j, ¬(π.symm j).val < t → ftes_pos s π t j = s j := by
      intro j h
      unfold ftes_pos
      rw [actv, if_neg h]
      rfl
    have hp : ftes_pos s π t (π i) = s (π i) := pnot (π i) (by rw [hsi]; omega)
    have hp1 : ftes_pos s π (t + 1) (π i) = ftes_f (s (π i)) (if s (π i) = 1 then 1 else 0) 1 := by
      unfold ftes_pos
      rw [hai1, hq]
    have e0 : ∀ i', ftes_key s (π i') = 0 → i'.val = t → ftes_pos s π t j0 = 0 := by
      intro i' hki hi't
      rw [pnot j0 (by have := hafter j0 i' (by omega); omega),
        hj0]
    have eC : ∀ i', ftes_key s (π i') ≠ 0 → i'.val = t → ftes_pos s π t C = 4 := by
      intro i' hne hi't
      rw [pact C (by have := hbefore C i' (by omega); omega), hC]
      decide
    rcases hk (π i) with ⟨hkey, hs⟩ | ⟨hkey, hs⟩ | ⟨hkey, hs⟩
    · -- a robot on `3`: it steps to `4`
      rw [hp1, hs]
      by_cases ht0 : t = 0
      · subst ht0
        have hpos0 : ftes_pos s π 0 = s := funext (ftes_pos_zero s π)
        rw [hpos0, hs, ftes_o, if_pos rfl, if_pos rfl, hd0 _ hs]
        decide
      · have hz : s (π ⟨0, by omega⟩) = 3 := by
          have hle : ftes_key s (π ⟨0, by omega⟩) ≤ ftes_key s (π i) :=
            hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
          rcases hk (π ⟨0, by omega⟩) with ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩
          · exact h
          · omega
          · omega
        have hz4 : ftes_pos s π t (π ⟨0, by omega⟩) = 4 := by
          rw [pact _ (by rw [Equiv.symm_apply_apply]; show 0 < t; omega), hz]
          decide
        have e1 : ftes_pos s π t j1 = 1 := by
          rw [pnot j1 (by
            have := hafter j1 i (by omega); omega), hj1]
        have hall4 : ∀ j, ftes_pos s π t j = 0 ∨ ftes_pos s π t j = 1 ∨
            ftes_pos s π t j = 3 ∨ ftes_pos s π t j = 4 := by
          intro j
          rcases hrange t j with h | h | h
          · rw [h]; rcases hall j with h' | h' | h' <;> rw [h'] <;> decide
          · rw [h]; decide
          · rw [h]; decide
        have hv := view_eq_ite_four (ftes_pos s π t) 0 1 3 4 hall4 ⟨j0, e0 i hkey hit⟩ ⟨j1, e1⟩
          ⟨π i, hp.trans hs⟩ ⟨_, hz4⟩
        rw [ftes_dest, hp, hs, ftes_o, if_pos rfl, if_neg ht0, hv, ftes_m4, hA4]
        decide
    · -- a robot on `1` in `{4,0,1}`: it steps in, onto `0`
      rw [hp1, hs]
      have hall3 : ∀ j, ftes_pos s π t j = 0 ∨ ftes_pos s π t j = 1 ∨
          ftes_pos s π t j = 4 := by
        intro j
        rcases hk j with ⟨kj, sj⟩ | ⟨kj, sj⟩ | ⟨kj, sj⟩
        · right; right
          rw [pact j (by have := hbefore j i (by omega); omega), sj]
          decide
        · by_cases hjt : (π.symm j).val < t
          · left
            rw [pact j hjt, sj]
            decide
          · right; left
            rw [pnot j hjt, sj]
        · left
          rw [pnot j (by have := hafter j i (by omega); omega), sj]
      have hv := view_eq_ite_three (ftes_pos s π t) 0 1 4 hall3
        ⟨j0, by rw [pnot j0 (by
          have := hafter j0 i (by omega); omega), hj0]⟩
        ⟨π i, hp.trans hs⟩ ⟨C, eC i (by omega) hit⟩
      rw [ftes_dest, hp, hs, ftes_o, if_neg (show (1 : ZMod 5) ≠ 3 by decide),
        if_neg (show (1 : ZMod 5) ≠ 0 by decide), hv, ftes_w1t, hb34]
      decide
    · -- a robot on `0` in `{4,0}`: it crosses to `4`
      rw [hp1, hs]
      have hall2 : ∀ j, ftes_pos s π t j = 0 ∨ ftes_pos s π t j = 4 := by
        intro j
        rcases hk j with ⟨kj, sj⟩ | ⟨kj, sj⟩ | ⟨kj, sj⟩
        · right
          rw [pact j (by have := hbefore j i (by omega); omega), sj]
          decide
        · left
          rw [pact j (by have := hbefore j i (by omega); omega), sj]
          decide
        · by_cases hjt : (π.symm j).val < t
          · right
            rw [pact j hjt, sj]
            decide
          · left
            rw [pnot j hjt, sj]
      have hv := ftes_view2 (ftes_pos s π t) 0 4 hall2 ⟨π i, hp.trans hs⟩
        ⟨C, eC i (by omega) hit⟩
      rw [ftes_dest, hp, hs, ftes_o, if_neg (show (0 : ZMod 5) ≠ 3 by decide), if_pos rfl,
        hv, ftes_u0f, hT]
      decide
  · -- later rounds: every robot is on `0` or `4`, and the activated robot crosses
    have hall2 : ∀ j, ftes_pos s π t j = 0 ∨ ftes_pos s π t j = 4 := by
      intro j
      unfold ftes_pos
      exact ftes_range _ _ _ (by unfold ftes_act; omega)
    obtain ⟨x, y, hxy⟩ := ftes_apart rfl s π hmono C j1 j0 hC hj1 hj0 t
    obtain ⟨a0, ha0, a4, ha4⟩ : ∃ a0, ftes_pos s π t a0 = 0 ∧ ∃ a4, ftes_pos s π t a4 = 4 := by
      rcases hall2 x with hx | hx <;> rcases hall2 y with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · exact ⟨x, hx, y, hy⟩
      · exact ⟨y, hy, x, hx⟩
      · exact absurd (hx.trans hy.symm) hxy
    have hv := ftes_view2 (ftes_pos s π t) 0 4 hall2 ⟨a0, ha0⟩ ⟨a4, ha4⟩
    have hflip : ftes_pos s π (t + 1) (π i) = if ftes_pos s π t (π i) = 0 then 4 else 0 := by
      unfold ftes_pos
      rw [hai1, hai]
      exact ftes_flip _ _ _ hq
    rw [hflip]
    rcases hall2 (π i) with h | h
    · rw [h, if_pos rfl, ftes_dest, h, ftes_o, if_neg (show (0 : ZMod 5) ≠ 3 by decide),
        if_pos rfl, hv, ftes_u0f, hT]
      decide
    · rw [h, if_neg (show (4 : ZMod 5) ≠ 0 by decide), ftes_dest, h, ftes_o,
        if_neg (show (4 : ZMod 5) ≠ 3 by decide), if_neg (show (4 : ZMod 5) ≠ 0 by decide),
        hv, ftes_u4t, hT]
      decide

/-- Shuttle case of the five-ring tower impossibility. Under no multiplicity detection, a sequential round-robin scheduler, ring size `5`, starts only on `{0, 1, 3}` with at least two robots on `0`, at least one on `1` and at least two on `3`, and the stated rule values — `h3` (`{0, 2, 3}` does not stay), `h1`/`h2` (the three-node views `{0, 1, 3}` and `{0, 2, 4}` move `fwd`/`bwd`), `hA1`/`hA4` (the four-node views), `hM2`/`hM3` (the far-robot views do not move toward the hole), `hf12` (`{0, 1, 2}` moves `fwd`), `hb34` (`{0, 3, 4}` moves `bwd`), `hmid` (the middle view `{0, 1, 4}` stays) and `hT` (the two-node view `{0, 1}` moves `fwd`) — there is an execution of `alg` on `w` that never gathers. The proof uses `h3`, `hA4`, `hb34` and `hT` together with the start and order hypotheses. -/
theorem fiveTower_moveT_towardManyAdjOutEndInShuttle (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hM2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .fwd)
    (hM3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .bwd)
    (hf12 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd)
    (hb34 : alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- the pair-crossing, `M1`, far-robot, `{0,1,2}` and middle values are not needed here
  clear h1 h2 hA1 hM2 hM3 hf12 hmid
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  obtain ⟨C, -, -, hC, -⟩ := hc
  have hk : 0 < alg.robots := Fin.pos C
  let π : Equiv.Perm (Fin alg.robots) := Tuple.sort (ftes_key (w.start alg.robots))
  have hmono : Monotone (ftes_key (w.start alg.robots) ∘ π) := Tuple.monotone_sort _
  obtain ⟨o, hod⟩ := ftes_core h5 alg (w.start alg.robots) π hall ⟨i0, hi0⟩ ⟨i1, hi1⟩ ⟨C, hC⟩
    hmono h3 hA4 hb34 hT
  refine ⟨{ pos := ftes_pos (w.start alg.robots) π
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := o
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · exact funext (ftes_pos_zero _ π)
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    subst hj'
    rw [hm]
    exact hod t _ rfl
  · exact ftes_idle _ π hk t j (fun h => hj (Set.mem_singleton_iff.mpr h))
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hfin : (⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩ :
          Fin alg.robots) = π.symm a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π ⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩
      rw [hfin]
      exact (π.apply_symm_apply a).symm
    · show ({π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} : Set (Fin alg.robots)) = {π j}
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = j from Fin.ext htj]
  · exact not_gathers_of_forall fun t hg => by
      obtain ⟨x, y, hxy⟩ := ftes_apart h5 _ π hmono C i1 i0 hC hi1 hi0 t
      exact hxy (hg x y)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
