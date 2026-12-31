module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiM4
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiW1t
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out: case Freeze (three consecutive nodes freeze)

Piece of hub task 1540 (`RingRRUC.fiveTower_moveT_towardManyAdjOut`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).

Case: on three consecutive nodes the middle robot stays (`move {0,1,4} = stay`) and an end robot can stay (`move {0,1,2} = stay` or `move {0,3,4} = stay`).  EXPLICIT ADVERSARY: order π = the `a-1` first robots on `0`, one robot on `1`, the last robot on `0`, the other `b-1` robots on `1`, then all `c` robots on `3`.  Round 1: the pair robots cross (robot on `0` with orientation `true` sees `{0,1,3}`, fwd to `1`; robot on `1` with orientation `true` sees `{0,2,4}`, bwd to `0`); counts on `0` go `a, …, 1, 2, 1, …, b` and on `1` stay at least `1`; configuration stays `{0,1,3}`.  Then the first robot on `3` sees `V3`, moved to `4` (orientation chosen); hole `2`; the other robots on `3` are hole-neighbours: orientation `true` sees `M4 = {0,1,2,3}` fwd, to `4`.  End of round 1: `b` on `0`, `a` on `1`, `c` on `4`: three consecutive `{4,0,1}`.  From then on every activated robot stays: the middle robot on `0` sees `{0,1,4}` (stay); an end robot (on `1` or `4`) sees `{0,3,4}` or `{0,1,2}` depending on the orientation, and the adversary picks the one whose rule value is `stay`.  Never gathered (at least three occupied nodes at all times).  This case needs no hypothesis on `M2`, `M3`.  Patterns: `RingRRUC/FiveTowerMoveTTowardManyFreeze.lean`, `RingRRUC/FiveTowerFreeze.lean` (RR execution that freezes after a prefix).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutFreeze` | PROVED |

Proof (hub task 2431).  A simpler adversary than the one suggested above: the round-robin order
puts every robot on `3` first (`Tuple.sort` of the key "on `3`"), the robots on `0` and `1` after
them.  The first robot on `3` sees `V3` and is sent to `4`; each later robot on `3` still sees the
four-node configuration `{0,1,3,4}` (hole `2`) and, with orientation `true`, sees `M4`, so it also
steps to `4`.  When the last robot on `3` has moved, the occupied nodes are `{4,0,1}` (three
consecutive), and every later activation stays: the middle robot on `0` sees `{0,1,4}` in both
orientations, an end robot on `1` or `4` gets the orientation in which it sees the end view whose
rule value is `stay`.  The robots on `0` and `1` never move, so the run is never gathered.  This
uses only `V3 ≠ stay`, `M4 = fwd`, the middle and end stays.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views of three and four occupied nodes -/

/-- Unfolds `dest .none` for robot `j` in configuration `c` under orientation `o`: the destination is `c j + sign o * (alg.move n (view .none c (c j) o)).delta`, i.e. the robot's current node shifted by the signed `delta` of the move prescribed for the view it sees. No hypothesis is used. -/
theorem fmaf_dest {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (j : Fin alg.robots) :
    dest .none alg c o j = c j + sign o * (alg.move n (view .none c (c j) o)).delta := rfl

/-- `M4` seen from `3` in `{0,1,3,4}`, orientation `true`. -/
theorem fmaf_m4 :
    (fun z : ZMod 5 => if ((3 : ZMod 5) + sign true * z = 0 ∨ (3 : ZMod 5) + sign true * z = 1 ∨
      (3 : ZMod 5) + sign true * z = 3 ∨ (3 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  five_m4_view_true

/-- The view seen from node `0` with orientation `true` in the occupied set `{0, 1, 4}` on `ZMod 5`, as a function of the offset `z`: the test `(0 : ZMod 5) + sign true * z = 0 ∨ … = 1 ∨ … = 4` holds exactly when `z = 0 ∨ z = 1 ∨ z = 4`. This is the normal form of the middle view `{0, 1, 4}` at node `0`. -/
theorem fmaf_w0t :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign true * z = 0 ∨ (0 : ZMod 5) + sign true * z = 1 ∨
      (0 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- The view seen from node `0` with orientation `false` in the occupied set `{0, 1, 4}` on `ZMod 5`: the test `(0 : ZMod 5) + sign false * z = 0 ∨ … = 1 ∨ … = 4` holds exactly when `z = 0 ∨ z = 1 ∨ z = 4`. Since `sign false = -1`, this is the same normal form as for orientation `true`, the set `{0, 1, 4}` being symmetric under negation in `ZMod 5`. -/
theorem fmaf_w0f :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign false * z = 0 ∨ (0 : ZMod 5) + sign false * z = 1 ∨
      (0 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- The view seen from node `1` with orientation `true` in the occupied set `{0, 1, 4}` on `ZMod 5`: the test `(1 : ZMod 5) + sign true * z = 0 ∨ … = 1 ∨ … = 4` holds exactly when `z = 0 ∨ z = 3 ∨ z = 4` (the offsets from `1` to `1`, `4` and `0`). This is the end view at node `1` in the form used by `fmaf_frozen`. -/
theorem fmaf_w1t :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign true * z = 0 ∨ (1 : ZMod 5) + sign true * z = 1 ∨
      (1 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 :=
  five_w1t_view_true

/-- The view seen from node `1` with orientation `false` in the occupied set `{0, 1, 4}` on `ZMod 5`: the test `(1 : ZMod 5) + sign false * z = 0 ∨ … = 1 ∨ … = 4` holds exactly when `z = 0 ∨ z = 1 ∨ z = 2` (the offsets from `1` to `1`, `0` and `4`, under `sign false = -1`). This is the other end view at node `1`. -/
theorem fmaf_w1f :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign false * z = 0 ∨ (1 : ZMod 5) + sign false * z = 1 ∨
      (1 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- The view seen from node `4` with orientation `true` in the occupied set `{0, 1, 4}` on `ZMod 5`: the test `(4 : ZMod 5) + sign true * z = 0 ∨ … = 1 ∨ … = 4` holds exactly when `z = 0 ∨ z = 1 ∨ z = 2` (the offsets from `4` to `4`, `0` and `1`). This is the end view at node `4` in the form used by `fmaf_frozen`. -/
theorem fmaf_w4t :
    (fun z : ZMod 5 => if ((4 : ZMod 5) + sign true * z = 0 ∨ (4 : ZMod 5) + sign true * z = 1 ∨
      (4 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- The view seen from node `4` with orientation `false` in the occupied set `{0, 1, 4}` on `ZMod 5`: the test `(4 : ZMod 5) + sign false * z = 0 ∨ … = 1 ∨ … = 4` holds exactly when `z = 0 ∨ z = 3 ∨ z = 4` (the offsets from `4` to `4`, `1` and `0`, under `sign false = -1`). This is the other end view at node `4`. -/
theorem fmaf_w4f :
    (fun z : ZMod 5 => if ((4 : ZMod 5) + sign false * z = 0 ∨ (4 : ZMod 5) + sign false * z = 1 ∨
      (4 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-! ## The run: robots on `3` first, then everything freezes on `{4,0,1}` -/

/-- The positions at step `t`: a robot of the start on `3` is on `4` once it has been activated
(its place in the order `π` is before `t`); every other robot stays on its start node. -/
def fmaf_pos {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ZMod n :=
  if s j = 3 ∧ (π.symm j).val < t then 4 else s j

/-- The orientation given to a robot on `p` at step `t`. -/
def fmaf_o {n : ℕ} (o0 bE : Bool) (t : ℕ) (p : ZMod n) : Bool :=
  if p = 3 then (if t = 0 then o0 else true) else if p = 1 then bE else !bE

/-- At step `0` no robot has been activated yet, since `(π.symm j).val < 0` is impossible; hence `fmaf_pos s π 0 j = s j`, the start node of robot `j`. No hypothesis on `s`, `π` or `j` is used beyond their types. -/
theorem fmaf_pos_zero {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (j : Fin k) :
    fmaf_pos s π 0 j = s j :=
  if_neg (show ¬(s j = 3 ∧ (π.symm j).val < 0) from fun h => Nat.not_lt_zero _ h.2)

/-- If `h : s j ≠ 3`, robot `j` did not start on `3`, so the `fmaf_pos` condition `s j = 3 ∧ (π.symm j).val < t` never holds at any step `t`; hence `fmaf_pos s π t j = s j` for every `t`. Robots starting on `0` or `1` therefore never move in this run. -/
theorem fmaf_pos_of_ne {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (t : ℕ)
    (j : Fin k) (h : s j ≠ 3) : fmaf_pos s π t j = s j :=
  if_neg (show ¬(s j = 3 ∧ (π.symm j).val < t) from fun h' => h h'.1)

/-- If `h : s j = 3` and `hlt : (π.symm j).val < t`, then robot `j` started on `3` and its place in the order `π` is strictly before step `t`, so it has already been activated and moved; hence `fmaf_pos s π t j = 4`. -/
theorem fmaf_pos_of_lt {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (t : ℕ)
    (j : Fin k) (h : s j = 3) (hlt : (π.symm j).val < t) : fmaf_pos s π t j = 4 :=
  if_pos (show s j = 3 ∧ (π.symm j).val < t from ⟨h, hlt⟩)

/-- If `h : s j = 3` and `hle : t ≤ (π.symm j).val`, then robot `j` started on `3` but its place in the order `π` is not strictly before step `t`, so it has not yet been activated by step `t`; hence `fmaf_pos s π t j = 3`, its start node. -/
theorem fmaf_pos_of_le {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (t : ℕ)
    (j : Fin k) (h : s j = 3) (hle : t ≤ (π.symm j).val) : fmaf_pos s π t j = 3 :=
  (if_neg (show ¬(s j = 3 ∧ (π.symm j).val < t) from
    fun h' => absurd h'.2 (Nat.not_lt.mpr hle))).trans h

/-- With `hk : 0 < k`, if `hj : j ≠ π ⟨t % k, Nat.mod_lt _ hk⟩`, i.e. robot `j` is not the robot activated at step `t`, then its position is unchanged from step `t` to step `t + 1`: `fmaf_pos s π (t + 1) j = fmaf_pos s π t j`. This holds both for robots starting on `3` (whose move happens exactly at their activation step) and for all other robots. -/
theorem fmaf_idle {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k)) (hk : 0 < k)
    (t : ℕ) (j : Fin k) (hj : j ≠ π ⟨t % k, Nat.mod_lt _ hk⟩) :
    fmaf_pos s π (t + 1) j = fmaf_pos s π t j := by
  have hne : (π.symm j).val ≠ t := by
    intro h
    apply hj
    have e : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = π.symm j :=
      Fin.ext (show t % k = (π.symm j).val by
        rw [← h]
        exact Nat.mod_eq_of_lt (π.symm j).isLt)
    rw [e, Equiv.apply_symm_apply]
  unfold fmaf_pos
  by_cases h3 : s j = 3
  · by_cases hlt : (π.symm j).val < t
    · rw [if_pos (show s j = 3 ∧ (π.symm j).val < t + 1 from ⟨h3, by omega⟩),
        if_pos (show s j = 3 ∧ (π.symm j).val < t from ⟨h3, hlt⟩)]
    · rw [if_neg (show ¬(s j = 3 ∧ (π.symm j).val < t + 1) from
          fun h => hne (by have := h.2; omega)),
        if_neg (show ¬(s j = 3 ∧ (π.symm j).val < t) from fun h => hlt h.2)]
  · rw [if_neg (show ¬(s j = 3 ∧ (π.symm j).val < t + 1) from fun h => h3 h.1),
      if_neg (show ¬(s j = 3 ∧ (π.symm j).val < t) from fun h => h3 h.1)]

/-- On the three consecutive nodes `{4,0,1}` every robot stays under the orientation `fmaf_o`. -/
theorem fmaf_frozen (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (hall : ∀ j, c j = 0 ∨ c j = 1 ∨ c j = 4) (h0 : ∃ j, c j = 0) (h1 : ∃ j, c j = 1)
    (h4 : ∃ j, c j = 4)
    (hmid : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (bE : Bool)
    (hE1 : bE = true → alg.move 5 (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hE2 : bE = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay)
    (o0 : Bool) (t : ℕ) (j : Fin alg.robots) :
    dest .none alg c (fmaf_o o0 bE t (c j)) j = c j := by
  have hv := view_eq_ite_three c 0 1 4 hall h0 h1 h4
  rw [fmaf_dest]
  rcases hall j with h | h | h <;> rw [h]
  · rw [fmaf_o, if_neg (show (0 : ZMod 5) ≠ 3 by decide),
      if_neg (show (0 : ZMod 5) ≠ 1 by decide), hv]
    cases bE
    · rw [Bool.not_false, fmaf_w0t, hmid]
      decide
    · rw [Bool.not_true, fmaf_w0f, hmid]
      decide
  · rw [fmaf_o, if_neg (show (1 : ZMod 5) ≠ 3 by decide), if_pos rfl, hv]
    cases bE
    · rw [fmaf_w1f, hE2 rfl]
      decide
    · rw [fmaf_w1t, hE1 rfl]
      decide
  · rw [fmaf_o, if_neg (show (4 : ZMod 5) ≠ 3 by decide),
      if_neg (show (4 : ZMod 5) ≠ 1 by decide), hv]
    cases bE
    · rw [Bool.not_false, fmaf_w4t, hE2 rfl]
      decide
    · rw [Bool.not_true, fmaf_w4f, hE1 rfl]
      decide

theorem fmaf_ne {n : ℕ} (h5 : n = 5) :
    (0 : ZMod n) ≠ 3 ∧ (1 : ZMod n) ≠ 3 ∧ (0 : ZMod n) ≠ 1 := by
  subst h5
  decide

/-- Every step of the run follows the rule (the step of the robot activated at `t`). -/
theorem fmaf_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (s : Fin alg.robots → ZMod n)
    (π : Equiv.Perm (Fin alg.robots))
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1)
    (hc3 : ∃ j, s j = 3)
    (hmono : Monotone ((fun j => if s j = 3 then (0 : ℕ) else 1) ∘ π))
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hA4 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hmid : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (hst : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ o : ℕ → Fin alg.robots → Bool, ∀ (t : ℕ) (i : Fin alg.robots),
      i.val = t % alg.robots →
      fmaf_pos s π (t + 1) (π i) = dest .none alg (fmaf_pos s π t) (o t (π i)) (π i) := by
  subst h5
  obtain ⟨j0, hj0⟩ := h0
  obtain ⟨j1, hj1⟩ := h1
  obtain ⟨C, hC⟩ := hc3
  have n03 : (0 : ZMod 5) ≠ 3 := by decide
  have n13 : (1 : ZMod 5) ≠ 3 := by decide
  have hm' : ∀ a b : Fin alg.robots, a ≤ b → s (π b) = 3 → s (π a) = 3 := by
    intro a b hab hb
    have h' : (if s (π a) = 3 then (0 : ℕ) else 1) ≤ (if s (π b) = 3 then (0 : ℕ) else 1) :=
      hmono hab
    rw [if_pos hb] at h'
    by_contra hna
    rw [if_neg hna] at h'
    omega
  have hv0 := view_eq_ite_three s 0 1 3 hall ⟨j0, hj0⟩ ⟨j1, hj1⟩ ⟨C, hC⟩
  obtain ⟨o0, hd0⟩ : ∃ o0 : Bool, ∀ j, s j = 3 → dest .none alg s o0 j = 4 := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · refine ⟨true, fun j hj => ?_⟩
      rw [fmaf_dest, hj, hv0, tower5_v3_true, hmv]
      decide
    · refine ⟨false, fun j hj => ?_⟩
      rw [fmaf_dest, hj, hv0, tower5_v3_false, hmv]
      decide
  obtain ⟨bE, hE1, hE2⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay) := by
    rcases hst with h | h
    · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩
    · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
  refine ⟨fun t j => fmaf_o o0 bE t (fmaf_pos s π t j), fun t i hiv => ?_⟩
  show fmaf_pos s π (t + 1) (π i) =
    dest .none alg (fmaf_pos s π t) (fmaf_o o0 bE t (fmaf_pos s π t (π i))) (π i)
  have hsi : π.symm (π i) = i := Equiv.symm_apply_apply π i
  by_cases hcase : s (π i) = 3 ∧ t < alg.robots
  · obtain ⟨hj3, htk⟩ := hcase
    have hit : i.val = t := by rw [hiv]; exact Nat.mod_eq_of_lt htk
    have hp : fmaf_pos s π t (π i) = 3 :=
      fmaf_pos_of_le s π t (π i) hj3 (by rw [hsi]; omega)
    have hp1 : fmaf_pos s π (t + 1) (π i) = 4 :=
      fmaf_pos_of_lt s π (t + 1) (π i) hj3 (by rw [hsi]; omega)
    by_cases ht0 : t = 0
    · subst ht0
      have hpos0 : fmaf_pos s π 0 = s := funext (fmaf_pos_zero s π)
      rw [hp1, hpos0, hj3, fmaf_o, if_pos rfl, if_pos rfl]
      exact (hd0 _ hj3).symm
    · have hz : s (π ⟨0, by omega⟩) = 3 :=
        hm' ⟨0, by omega⟩ i (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) hj3
      have hz4 : fmaf_pos s π t (π ⟨0, by omega⟩) = 4 :=
        fmaf_pos_of_lt s π t _ hz (by rw [Equiv.symm_apply_apply]; show 0 < t; omega)
      have hall4 : ∀ j, fmaf_pos s π t j = 0 ∨ fmaf_pos s π t j = 1 ∨
          fmaf_pos s π t j = 3 ∨ fmaf_pos s π t j = 4 := by
        intro j
        unfold fmaf_pos
        split_ifs
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rcases hall j with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
      have e0 : fmaf_pos s π t j0 = 0 :=
        (fmaf_pos_of_ne s π t j0 (by rw [hj0]; exact n03)).trans hj0
      have e1 : fmaf_pos s π t j1 = 1 :=
        (fmaf_pos_of_ne s π t j1 (by rw [hj1]; exact n13)).trans hj1
      have hv := view_eq_ite_four (fmaf_pos s π t) 0 1 3 4 hall4 ⟨j0, e0⟩ ⟨j1, e1⟩ ⟨π i, hp⟩
        ⟨_, hz4⟩
      rw [hp1, fmaf_dest, hp, fmaf_o, if_pos rfl, if_neg ht0, hv, fmaf_m4, hA4]
      decide
  · have hdone : ∀ j, s j = 3 → (π.symm j).val < t := by
      intro j hj
      by_contra hlt
      have hτ := (π.symm j).isLt
      have htk : t < alg.robots := by omega
      have hit : i.val = t := by rw [hiv]; exact Nat.mod_eq_of_lt htk
      have hle : i ≤ π.symm j := Fin.le_iff_val_le_val.mpr (by omega)
      exact hcase ⟨hm' _ _ hle (by rw [Equiv.apply_symm_apply]; exact hj), htk⟩
    have hfin : ∀ u, t ≤ u → ∀ j, fmaf_pos s π u j = if s j = 3 then 4 else s j := by
      intro u hu j
      by_cases h : s j = 3
      · have := hdone j h
        rw [if_pos h]
        exact fmaf_pos_of_lt s π u j h (by omega)
      · rw [if_neg h]
        exact fmaf_pos_of_ne s π u j h
    have hall3 : ∀ j, fmaf_pos s π t j = 0 ∨ fmaf_pos s π t j = 1 ∨ fmaf_pos s π t j = 4 := by
      intro j
      rw [hfin t le_rfl j]
      by_cases h : s j = 3
      · rw [if_pos h]
        exact Or.inr (Or.inr rfl)
      · rw [if_neg h]
        rcases hall j with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact absurd h' h
    have e0 : fmaf_pos s π t j0 = 0 :=
      (fmaf_pos_of_ne s π t j0 (by rw [hj0]; exact n03)).trans hj0
    have e1 : fmaf_pos s π t j1 = 1 :=
      (fmaf_pos_of_ne s π t j1 (by rw [hj1]; exact n13)).trans hj1
    have e4 : fmaf_pos s π t C = 4 := by rw [hfin t le_rfl, if_pos hC]
    rw [fmaf_frozen alg (fmaf_pos s π t) hall3 ⟨j0, e0⟩ ⟨j1, e1⟩ ⟨C, e4⟩ hmid bE hE1 hE2 o0 t
      (π i), hfin (t + 1) (Nat.le_succ t), hfin t le_rfl]

theorem fiveTower_moveT_towardManyAdjOutFreeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (hst : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  -- the pair-crossing and `M1` values are not needed by this adversary
  clear h1 h2 hA1
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  obtain ⟨C, -, -, hC, -⟩ := hc
  have hk : 0 < alg.robots := Fin.pos C
  let π : Equiv.Perm (Fin alg.robots) :=
    Tuple.sort (fun j => if w.start alg.robots j = 3 then (0 : ℕ) else 1)
  obtain ⟨o, hod⟩ := fmaf_core h5 alg (w.start alg.robots) π hall ⟨i0, hi0⟩ ⟨i1, hi1⟩ ⟨C, hC⟩
    (Tuple.monotone_sort _) h3 hA4 hmid hst
  refine ⟨{ pos := fmaf_pos (w.start alg.robots) π
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := o
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · exact funext (fmaf_pos_zero _ π)
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    subst hj'
    rw [hm]
    exact hod t _ rfl
  · exact fmaf_idle _ π hk t j (fun h => hj (Set.mem_singleton_iff.mpr h))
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
  · refine not_gathers_of_forall fun t hg => ?_
    have h01 : fmaf_pos (w.start alg.robots) π t i0 = fmaf_pos (w.start alg.robots) π t i1 :=
      hg i0 i1
    obtain ⟨n03, n13, n01⟩ := fmaf_ne h5
    rw [fmaf_pos_of_ne _ π t i0 (by rw [hi0]; exact n03),
      fmaf_pos_of_ne _ π t i1 (by rw [hi1]; exact n13), hi0, hi1] at h01
    exact n01 h01

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
