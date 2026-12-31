module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiM4
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiW1t
public import Mathlib.Data.Fin.Tuple.Sort
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiCnt2

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out, ends step in: case Freeze (mid view stays, two-adjacent view stays)

Piece of hub task 2434 (`RingRRUC.fiveTower_moveT_towardManyAdjOutEndIn`, via 1540, 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).  Two-node view `{0,1}` (mirror `{0,4}`): `fwd` steps onto the other node, `bwd` steps away.

Case (on top of #2434's: far robots never step toward the hole, `move {0,1,2} = fwd`, `move {0,3,4} = bwd`): the middle robot of three consecutive nodes stays (`move {0,1,4} = stay`) and a robot of a two-node configuration on adjacent nodes stays (`move {0,1} = stay`; `{0,4}` is its mirror).  EXPLICIT ADVERSARY: order pattern `01033` (the `a-1` first robots on `0`, one robot on `1`, the last robot on `0`, the other robots on `1`, then all on `3`).  Round 1: pair robots cross (`V1`/`V2`), the robots on `3` go to `4` (`V3` sent to `4`, then `M4`/`M1` hole-neighbours step out); then three consecutive `{4,0,1}`; in round 2 the ends drain into the middle (`{0,1,2}` fwd, `{0,3,4}` bwd), the middle robots stay, and the run reaches two adjacent occupied nodes `{4,0}` where every robot stays forever (frozen, never gathered).  Trace: `python3 ownscratch/lane1/t1540/tr2.py "{13:0,11:0,9:0,3:1,12:-1,1:0,8:0}" any 2,1,2 3,1,2 2,2,2 3,1,3`.  Pattern: `RingRRUC/FiveTowerMoveTTowardManyAdjOutFreeze.lean` (sibling, frozen run with explicit order; copy and adapt helpers, do not import a proof file if it inflates the closure).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInFreeze` | PROVED |

Proof (hub task 2819).  A simpler adversary than the one suggested above: the round-robin order
puts the robots on `3` first, then those on `1`, then those on `0` (`Tuple.sort` of that key).
The first robot on `3` sees `V3` and is sent to `4`; each later robot on `3` sees `M4` (orientation
`true`) and steps to `4`.  The occupied nodes are then `{4,0,1}`; each robot on `1` sees the end
view `{0,3,4}` (orientation `true`) and steps in, onto `0`.  The occupied nodes are then `{4,0}`,
and every later activation stays: a robot on `0` (orientation `false`) and a robot on `4`
(orientation `true`) both see `{0,1}`.  The robots that started on `0` never move and those that
started on `3` stay on `3` or `4`, so the run is never gathered.  This uses only `V3 ≠ stay`,
`M4 = fwd`, `{0,3,4} = bwd` and `{0,1} = stay`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views of two, three and four occupied nodes -/

theorem ftei_dest {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (j : Fin alg.robots) :
    dest .none alg c o j = c j + sign o * (alg.move n (view .none c (c j) o)).delta := rfl

/-- `M4` seen from `3` in `{0,1,3,4}`, orientation `true`. -/
theorem ftei_m4 :
    (fun z : ZMod 5 => if ((3 : ZMod 5) + sign true * z = 0 ∨ (3 : ZMod 5) + sign true * z = 1 ∨
      (3 : ZMod 5) + sign true * z = 3 ∨ (3 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  five_m4_view_true

/-- The three-node view seen from `1` in `{0,1,4}` with orientation `true`, rewritten in terms of the offset `z`: the occupied offsets are `0` (node `1` itself), `3` (node `4`) and `4` (node `0`). -/
theorem ftei_w1t :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign true * z = 0 ∨ (1 : ZMod 5) + sign true * z = 1 ∨
      (1 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  five_w1t_view_true

/-- With no multiplicity detection, the capped count at `y` is `1` when `y` is one of the two occupied nodes `a` or `b` and `0` otherwise, provided every robot of `c` is on `a` or `b` (`hall`) and both nodes are occupied (`ha`, `hb`). -/
theorem ftei_cnt2 {n k : ℕ} (c : Fin k → ZMod n) (a b : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b) (ha : ∃ j, c j = a) (hb : ∃ j, c j = b) (y : ZMod n) :
    cap .none (count c y) = if (y = a ∨ y = b) then 1 else 0 :=
  Shared.FteiCnt2.cap_count_two_nodes c a b hall ha hb y

/-- The view from `p` with orientation `o` when every robot of `c` is on `a` or `b` (`hall`) and both nodes are occupied (`ha`, `hb`): offset `z` is occupied exactly when `p + sign o * z` equals `a` or `b`. This is `ftei_cnt2` at every offset. -/
theorem ftei_view2 {n k : ℕ} (c : Fin k → ZMod n) (a b : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b) (ha : ∃ j, c j = a) (hb : ∃ j, c j = b)
    (p : ZMod n) (o : Bool) :
    view .none c p o = fun z => if (p + sign o * z = a ∨ p + sign o * z = b) then 1 else 0 :=
  funext fun _ => ftei_cnt2 c a b hall ha hb _

/-- The two-node view seen from `0` in `{0,4}`, orientation `false`. -/
theorem ftei_u0f :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign false * z = 0 ∨
      (0 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- The two-node view seen from `4` in `{0,4}`, orientation `true`. -/
theorem ftei_u4t :
    (fun z : ZMod 5 => if ((4 : ZMod 5) + sign true * z = 0 ∨
      (4 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-! ## The run: robots on `3` first, then those on `1`, then those on `0` -/

/-- The place of a robot in the order: robots on `3` first, then on `1`, then on `0`. -/
def ftei_key {n k : ℕ} (s : Fin k → ZMod n) (j : Fin k) : ℕ :=
  if s j = 3 then 0 else if s j = 1 then 1 else 2

/-- The positions at step `t`: a robot activated before `t` is on `4` if it started on `3`,
on `0` otherwise; a robot not yet activated is on its start node. -/
def ftei_pos {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ZMod n :=
  if (π.symm j).val < t then (if s j = 3 then 4 else 0) else s j

/-- The orientation given to a robot on `p` at step `t`. -/
def ftei_o {n : ℕ} (o0 : Bool) (t : ℕ) (p : ZMod n) : Bool :=
  if p = 3 then (if t = 0 then o0 else true) else if p = 0 then false else true

/-- At step `0` no robot has been activated yet, so `ftei_pos s π 0 j` is still the starting node `s j`, whatever the activation order `π`. -/
theorem ftei_pos_zero {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (j : Fin k) :
    ftei_pos s π 0 j = s j :=
  if_neg (Nat.not_lt_zero _)

/-- A robot `j` other than the one activated at step `t`, namely `π ⟨t % k, Nat.mod_lt _ hk⟩`, keeps its position from step `t` to step `t + 1`: `ftei_pos` changes only for the activated robot. Here `hk` says the team is nonempty, so `t % k` is a valid index. -/
theorem ftei_idle {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (hk : 0 < k)
    (t : ℕ) (j : Fin k) (hj : j ≠ π ⟨t % k, Nat.mod_lt _ hk⟩) :
    ftei_pos s π (t + 1) j = ftei_pos s π t j := by
  have hne : (π.symm j).val ≠ t := by
    intro h
    apply hj
    have e : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = π.symm j :=
      Fin.ext (show t % k = (π.symm j).val by
        rw [← h]
        exact Nat.mod_eq_of_lt (π.symm j).isLt)
    rw [e, Equiv.apply_symm_apply]
  unfold ftei_pos
  by_cases hlt : (π.symm j).val < t
  · rw [if_pos hlt, if_pos (show (π.symm j).val < t + 1 by omega)]
  · rw [if_neg hlt, if_neg (show ¬(π.symm j).val < t + 1 by omega)]

/-- On the two adjacent nodes `{4,0}` every robot stays under the orientation `ftei_o`. -/
theorem ftei_frozen2 (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (hall : ∀ j, c j = 0 ∨ c j = 4) (h0 : ∃ j, c j = 0) (h4 : ∃ j, c j = 4)
    (hT : alg.move 5 (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (o0 : Bool) (t : ℕ) (j : Fin alg.robots) :
    dest .none alg c (ftei_o o0 t (c j)) j = c j := by
  have hv := ftei_view2 c 0 4 hall h0 h4
  rw [ftei_dest]
  rcases hall j with h | h <;> rw [h]
  · rw [ftei_o, if_neg (show (0 : ZMod 5) ≠ 3 by decide), if_pos rfl, hv, ftei_u0f, hT]
    decide
  · rw [ftei_o, if_neg (show (4 : ZMod 5) ≠ 3 by decide),
      if_neg (show (4 : ZMod 5) ≠ 0 by decide), hv, ftei_u4t, hT]
    decide

/-- On the `5`-ring (`h5`), a robot starting on `0` (`hi0`) and a robot starting on `3` (`hC`) are on different nodes at every step `t`: the first stays on `0` and the second is on `3` or, after activation, on `4`. Hence the run is never gathered. -/
theorem ftei_apart {n k : ℕ} (h5 : n = 5) (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (t : ℕ) (i0 C : Fin k) (hi0 : s i0 = 0) (hC : s C = 3) :
    ftei_pos s π t i0 ≠ ftei_pos s π t C := by
  subst h5
  unfold ftei_pos
  rw [hi0, hC, if_neg (show (0 : ZMod 5) ≠ 3 by decide), if_pos (rfl : (3 : ZMod 5) = 3)]
  split_ifs <;> decide

/-- Every step of the run follows the rule (the step of the robot activated at `t`). -/
theorem ftei_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (s : Fin alg.robots → ZMod n)
    (π : Equiv.Perm (Fin alg.robots))
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1)
    (hc3 : ∃ j, s j = 3)
    (hmono : Monotone (ftei_key s ∘ π))
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hA4 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hb34 : alg.move n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hT : alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay) :
    ∃ o : ℕ → Fin alg.robots → Bool, ∀ (t : ℕ) (i : Fin alg.robots),
      i.val = t % alg.robots →
      ftei_pos s π (t + 1) (π i) = dest .none alg (ftei_pos s π t) (o t (π i)) (π i) := by
  subst h5
  obtain ⟨j0, hj0⟩ := h0
  obtain ⟨j1, hj1⟩ := h1
  obtain ⟨C, hC⟩ := hc3
  have hk : ∀ j, (ftei_key s j = 0 ∧ s j = 3) ∨ (ftei_key s j = 1 ∧ s j = 1) ∨
      (ftei_key s j = 2 ∧ s j = 0) := by
    intro j
    unfold ftei_key
    rcases hall j with h | h | h <;> rw [h] <;> decide
  have kC : ftei_key s C = 0 := by
    unfold ftei_key
    rw [hC]
    decide
  have k1 : ftei_key s j1 = 1 := by
    unfold ftei_key
    rw [hj1]
    decide
  have hlt : ∀ a b : Fin alg.robots, ftei_key s (π a) < ftei_key s (π b) → a < b :=
    fun a b h => not_le.mp fun hba => absurd (hmono hba) (not_le.mpr h)
  have hbefore : ∀ j i, ftei_key s j < ftei_key s (π i) → (π.symm j).val < i.val :=
    fun j i h => hlt _ _ (by rw [Equiv.apply_symm_apply]; exact h)
  have hafter : ∀ j i, ftei_key s (π i) < ftei_key s j → i.val < (π.symm j).val :=
    fun j i h => hlt _ _ (by rw [Equiv.apply_symm_apply]; exact h)
  have p0 : ∀ t j, s j = 0 → ftei_pos s π t j = 0 := by
    intro t j h
    unfold ftei_pos
    rw [h, if_neg (show (0 : ZMod 5) ≠ 3 by decide)]
    split_ifs <;> rfl
  have pact : ∀ t j, (π.symm j).val < t → ftei_pos s π t j = if s j = 3 then 4 else 0 :=
    fun t j h => if_pos h
  have pnot : ∀ t j, ¬(π.symm j).val < t → ftei_pos s π t j = s j :=
    fun t j h => if_neg h
  have hv0 := view_eq_ite_three s 0 1 3 hall ⟨j0, hj0⟩ ⟨j1, hj1⟩ ⟨C, hC⟩
  obtain ⟨o0, hd0⟩ : ∃ o0 : Bool, ∀ j, s j = 3 → dest .none alg s o0 j = 4 := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · refine ⟨true, fun j hj => ?_⟩
      rw [ftei_dest, hj, hv0, tower5_v3_true, hmv]
      decide
    · refine ⟨false, fun j hj => ?_⟩
      rw [ftei_dest, hj, hv0, tower5_v3_false, hmv]
      decide
  refine ⟨fun t j => ftei_o o0 t (ftei_pos s π t j), fun t i hiv => ?_⟩
  show ftei_pos s π (t + 1) (π i) =
    dest .none alg (ftei_pos s π t) (ftei_o o0 t (ftei_pos s π t (π i))) (π i)
  have hsi : π.symm (π i) = i := Equiv.symm_apply_apply π i
  have e0 : ftei_pos s π t j0 = 0 := p0 t j0 hj0
  by_cases htk : t < alg.robots
  · have hit : i.val = t := by rw [hiv]; exact Nat.mod_eq_of_lt htk
    have hp : ftei_pos s π t (π i) = s (π i) := pnot t (π i) (by rw [hsi]; omega)
    have eC : ∀ i', ftei_key s (π i') ≠ 0 → i'.val = t → ftei_pos s π t C = 4 := by
      intro i' hne hi't
      rw [pact t C (by have := hbefore C i' (by omega); omega), if_pos hC]
    rcases hk (π i) with ⟨hkey, hs⟩ | ⟨hkey, hs⟩ | ⟨hkey, hs⟩
    · -- a robot on `3`: it steps to `4`
      have hp1 : ftei_pos s π (t + 1) (π i) = 4 := by
        rw [pact (t + 1) (π i) (by rw [hsi]; omega), if_pos hs]
      by_cases ht0 : t = 0
      · subst ht0
        have hpos0 : ftei_pos s π 0 = s := funext (ftei_pos_zero s π)
        rw [hp1, hpos0, hs, ftei_o, if_pos rfl, if_pos rfl]
        exact (hd0 _ hs).symm
      · have hz : s (π ⟨0, by omega⟩) = 3 := by
          have hle : ftei_key s (π ⟨0, by omega⟩) ≤ ftei_key s (π i) :=
            hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
          rcases hk (π ⟨0, by omega⟩) with ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩
          · exact h
          · omega
          · omega
        have hz4 : ftei_pos s π t (π ⟨0, by omega⟩) = 4 := by
          rw [pact t _ (by rw [Equiv.symm_apply_apply]; show 0 < t; omega), if_pos hz]
        have e1 : ftei_pos s π t j1 = 1 := by
          rw [pnot t j1 (by have := hafter j1 i (by omega); omega), hj1]
        have hall4 : ∀ j, ftei_pos s π t j = 0 ∨ ftei_pos s π t j = 1 ∨
            ftei_pos s π t j = 3 ∨ ftei_pos s π t j = 4 := by
          intro j
          unfold ftei_pos
          split_ifs
          · decide
          · decide
          · rcases hall j with h | h | h <;> rw [h] <;> decide
        have hv := view_eq_ite_four (ftei_pos s π t) 0 1 3 4 hall4 ⟨j0, e0⟩ ⟨j1, e1⟩
          ⟨π i, hp.trans hs⟩ ⟨_, hz4⟩
        rw [hp1, ftei_dest, hp, hs, ftei_o, if_pos rfl, if_neg ht0, hv, ftei_m4, hA4]
        decide
    · -- a robot on `1` in `{4,0,1}`: it steps in, onto `0`
      have hp1 : ftei_pos s π (t + 1) (π i) = 0 := by
        rw [pact (t + 1) (π i) (by rw [hsi]; omega), if_neg (by rw [hs]; decide)]
      have hall3 : ∀ j, ftei_pos s π t j = 0 ∨ ftei_pos s π t j = 1 ∨ ftei_pos s π t j = 4 := by
        intro j
        rcases hk j with ⟨kj, sj⟩ | ⟨kj, sj⟩ | ⟨kj, sj⟩
        · right; right
          rw [pact t j (by have := hbefore j i (by omega); omega), if_pos sj]
        · unfold ftei_pos
          rw [sj, if_neg (show (1 : ZMod 5) ≠ 3 by decide)]
          split_ifs
          · left; rfl
          · right; left; rfl
        · left
          exact p0 t j sj
      have hv := view_eq_ite_three (ftei_pos s π t) 0 1 4 hall3 ⟨j0, e0⟩ ⟨π i, hp.trans hs⟩
        ⟨C, eC i (by omega) hit⟩
      rw [hp1, ftei_dest, hp, hs, ftei_o, if_neg (show (1 : ZMod 5) ≠ 3 by decide),
        if_neg (show (1 : ZMod 5) ≠ 0 by decide), hv, ftei_w1t, hb34]
      decide
    · -- a robot on `0`: the others are on `{4,0}`, it stays
      have hall2 : ∀ j, ftei_pos s π t j = 0 ∨ ftei_pos s π t j = 4 := by
        intro j
        rcases hk j with ⟨kj, sj⟩ | ⟨kj, sj⟩ | ⟨kj, sj⟩
        · right
          rw [pact t j (by have := hbefore j i (by omega); omega), if_pos sj]
        · left
          rw [pact t j (by have := hbefore j i (by omega); omega),
            if_neg (by rw [sj]; decide)]
        · left
          exact p0 t j sj
      rw [ftei_frozen2 alg (ftei_pos s π t) hall2 ⟨j0, e0⟩ ⟨C, eC i (by omega) hit⟩ hT o0 t
        (π i), p0 (t + 1) (π i) hs, p0 t (π i) hs]
  · -- every robot has been activated: frozen on `{4,0}`
    have hact : ∀ u, t ≤ u → ∀ j, ftei_pos s π u j = if s j = 3 then 4 else 0 :=
      fun u hu j => pact u j (by have := (π.symm j).isLt; omega)
    have hall2 : ∀ j, ftei_pos s π t j = 0 ∨ ftei_pos s π t j = 4 := by
      intro j
      rw [hact t le_rfl j]
      split_ifs
      · right; rfl
      · left; rfl
    have eC : ftei_pos s π t C = 4 := by rw [hact t le_rfl, if_pos hC]
    rw [ftei_frozen2 alg (ftei_pos s π t) hall2 ⟨j0, e0⟩ ⟨C, eC⟩ hT o0 t (π i),
      hact (t + 1) (Nat.le_succ t), hact t le_rfl]

/-- Freeze case of the five-ring tower start. For no-multiplicity-detection ("hm") sequential round-robin ("hs", "ho") execution on the `5`-ring ("h5"), with every robot starting on `0`, `1` or `3` and at least two on `0`, one on `1` and two on `3` ("hn", "hc"), the rule values `h3` (the `{0,2,3}` view does not stay), `hA4` (the `{0,1,2,3}` view moves `fwd`), `hb34` (the `{0,3,4}` view moves `bwd`) and `hT` (the `{0,1}` view stays) suffice to build an execution that is never gathered: robots on `3` move to `4`, then those on `1` move in to `0`, and afterwards every robot stays on `{4,0}`. The remaining rule hypotheses `h1`, `h2`, `hA1`, `hM2`, `hM3`, `hf12` and `hmid` are not used by this proof. -/
theorem fiveTower_moveT_towardManyAdjOutEndInFreeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- the pair-crossing, `M1`, far-robot, `{0,1,2}` and middle values are not needed here
  clear h1 h2 hA1 hM2 hM3 hf12 hmid
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  obtain ⟨C, -, -, hC, -⟩ := hc
  have hk : 0 < alg.robots := Fin.pos C
  let π : Equiv.Perm (Fin alg.robots) := Tuple.sort (ftei_key (w.start alg.robots))
  obtain ⟨o, hod⟩ := ftei_core h5 alg (w.start alg.robots) π hall ⟨i0, hi0⟩ ⟨i1, hi1⟩ ⟨C, hC⟩
    (Tuple.monotone_sort _) h3 hA4 hb34 hT
  refine ⟨{ pos := ftei_pos (w.start alg.robots) π
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := o
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · exact funext (ftei_pos_zero _ π)
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    subst hj'
    rw [hm]
    exact hod t _ rfl
  · exact ftei_idle _ π hk t j (fun h => hj (Set.mem_singleton_iff.mpr h))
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
  · exact not_gathers_of_forall fun t hg =>
      ftei_apart h5 (w.start alg.robots) π t i0 C hi0 hC (hg i0 C)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
