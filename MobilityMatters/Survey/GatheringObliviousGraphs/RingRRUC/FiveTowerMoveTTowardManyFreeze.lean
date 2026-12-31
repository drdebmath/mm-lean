module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FteiM4

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3: case Freeze

Piece of hub task 1436 (`RingRRUC.fiveTower_moveT_towardMany`, via 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots (`0`, `1`) only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (view `V3 = {0,2,3}`) moves.

Four-node views (all nodes but one hole are occupied): `M1 = {0,2,3,4}` (hole at `+1`), `M4 = {0,1,2,3}` (hole at `-1`), `M2 = {0,1,3,4}` (hole at `+2`), `M3 = {0,1,2,4}` (hole at `-2`).  A robot next to the hole sees `M1` or `M4` (the adversary picks by the orientation): `M1`/`fwd` and `M4`/`bwd` step INTO the hole, `M1`/`bwd` and `M4`/`fwd` step OUT (to the far node on its other side).  A robot two steps from the hole sees `M2` or `M3`: `M2`/`fwd` and `M3`/`bwd` step TOWARD the hole, `M2`/`bwd` and `M3`/`fwd` CROSS to the other far node.  The first robot activated on `3` sees the symmetric `V3 = {0,2,3}`, moves (the adversary picks the side), and since two or more robots are on `3` the configuration becomes a four-node one (hole `2` or `4`).

Case of this file: Every robot of a four-node configuration can be made to stay. Suggested adversary: round-robin order with a robot on `3` first; it moves to `4` (or `2`); from then on every activated robot gets the orientation of a staying view (next to the hole `M1` or `M4`, far from it `M2` or `M3`), so the configuration `{0,1,3,4}` (resp. `{0,1,2,3}`) is frozen and never gathered. Pattern: `RingRRUC/FiveTowerFreeze.lean` (frozen run, `rrSchedule`) and `RingRRUC/FullTower.lean` (RR execution with a chosen order); the run is the start at time 0 and the frozen configuration afterwards.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyFreeze` | PROVED |

Proof (hub task 1538).  The adversary activates a robot `C` on `3` first (round robin with `C`
first) and sends it to `4` (its view `{0,2,3}` is symmetric and the rule moves there).  Another
robot stays on `3`, so the occupied nodes are `{0,1,3,4}` (hole `2`).  Afterwards a robot on `1`
or `3` is given the orientation in which it sees whichever of `M1`, `M4` stays, and a robot on
`0` or `4` the one in which it sees whichever of `M2`, `M3` stays, so the configuration is
constant after round 0; the robots on `0` and `1` never meet.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views of three and four occupied nodes -/

/-- View of a robot on `0` with orientation `true` (sign `+1`) when the occupied nodes of the 5-ring are `{0,1,3,4}` (hole at `2`): the indicator of the occupied nodes read from `0` is the one of `{0,1,3,4}`, i.e. the view `M2`. Proved by `decide` over `ZMod 5`. -/
theorem tmf_v0t :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign true * z = 0 ∨ (0 : ZMod 5) + sign true * z = 1 ∨ (0 : ZMod 5) + sign true * z = 3 ∨ (0 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on `0` with orientation `false` (sign `-1`) when the occupied nodes of the 5-ring are `{0,1,3,4}`: the indicator read from `0` is the one of `{0,1,2,4}`, i.e. the view `M3`. Proved by `decide` over `ZMod 5`. -/
theorem tmf_v0f :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign false * z = 0 ∨ (0 : ZMod 5) + sign false * z = 1 ∨ (0 : ZMod 5) + sign false * z = 3 ∨ (0 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on `1` with orientation `true` (sign `+1`) when the occupied nodes of the 5-ring are `{0,1,3,4}`: the indicator read from `1` is the one of `{0,2,3,4}`, i.e. the view `M1` (the robot is next to the hole). Proved by `decide` over `ZMod 5`. -/
theorem tmf_v1t :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign true * z = 0 ∨ (1 : ZMod 5) + sign true * z = 1 ∨ (1 : ZMod 5) + sign true * z = 3 ∨ (1 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on `1` with orientation `false` (sign `-1`) when the occupied nodes of the 5-ring are `{0,1,3,4}`: the indicator read from `1` is the one of `{0,1,2,3}`, i.e. the view `M4` (the robot is next to the hole). Proved by `decide` over `ZMod 5`. -/
theorem tmf_v1f :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign false * z = 0 ∨ (1 : ZMod 5) + sign false * z = 1 ∨ (1 : ZMod 5) + sign false * z = 3 ∨ (1 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on `3` with orientation `true` (sign `+1`) when the occupied nodes of the 5-ring are `{0,1,3,4}`: the indicator read from `3` is the one of `{0,1,2,3}`, i.e. the view `M4` (the robot is next to the hole). Proved by `decide` over `ZMod 5`. -/
theorem tmf_v3t :
    (fun z : ZMod 5 => if ((3 : ZMod 5) + sign true * z = 0 ∨ (3 : ZMod 5) + sign true * z = 1 ∨ (3 : ZMod 5) + sign true * z = 3 ∨ (3 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  five_m4_view_true

theorem tmf_v3f :
    (fun z : ZMod 5 => if ((3 : ZMod 5) + sign false * z = 0 ∨ (3 : ZMod 5) + sign false * z = 1 ∨ (3 : ZMod 5) + sign false * z = 3 ∨ (3 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

theorem tmf_v4t :
    (fun z : ZMod 5 => if ((4 : ZMod 5) + sign true * z = 0 ∨ (4 : ZMod 5) + sign true * z = 1 ∨ (4 : ZMod 5) + sign true * z = 3 ∨ (4 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

theorem tmf_v4f :
    (fun z : ZMod 5 => if ((4 : ZMod 5) + sign false * z = 0 ∨ (4 : ZMod 5) + sign false * z = 1 ∨ (4 : ZMod 5) + sign false * z = 3 ∨ (4 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-! ## The configuration after round 0 and the orientations afterwards -/

/-- The configuration after the robot `C` has moved from `3` to `4`. -/
def tmf_c1 {n k : ℕ} (s : Fin k → ZMod n) (C : Fin k) : Fin k → ZMod n :=
  fun j => if j = C then 4 else s j

/-- The positions: the start, then `tmf_c1` for good. -/
def tmf_pos {n k : ℕ} (s c1 : Fin k → ZMod n) (t : ℕ) : Fin k → ZMod n :=
  if t = 0 then s else c1

/-- The orientation of a robot on `p` after round 0 (`bA`: the hole-neighbour choice,
`bF`: the far choice). -/
def tmf_o {n : ℕ} (bA bF : Bool) (p : ZMod n) : Bool :=
  if p = 1 then bA else if p = 3 then !bA else if p = 0 then bF else !bF

theorem tmf_pos_zero {n k : ℕ} (s c1 : Fin k → ZMod n) : tmf_pos s c1 0 = s := if_pos rfl

theorem tmf_pos_succ {n k : ℕ} (s c1 : Fin k → ZMod n) (t : ℕ) : tmf_pos s c1 (t + 1) = c1 :=
  if_neg (Nat.succ_ne_zero t)

theorem tmf_pos_eq {n k : ℕ} (s : Fin k → ZMod n) (C : Fin k) (t : ℕ) (j : Fin k)
    (hj : j ≠ C) : tmf_pos s (tmf_c1 s C) t j = s j := by
  unfold tmf_pos
  split_ifs
  · rfl
  · exact if_neg hj

/-- The two steps of the adversary on the numerals of the ring of five nodes. -/
theorem tmf_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (s : Fin alg.robots → ZMod n)
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1)
    (C D : Fin alg.robots) (hCD : C ≠ D) (hC : s C = 3) (hD : s D = 3)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hadj : (alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hfar : (alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)) :
    ∃ (o0 : Bool) (o1 : Fin alg.robots → Bool) (j0 j1 : Fin alg.robots),
      dest .none alg s o0 C = 4 ∧
      (∀ j, dest .none alg (tmf_c1 s C) (o1 j) j = tmf_c1 s C j) ∧
      j0 ≠ C ∧ j1 ≠ C ∧ s j0 = 0 ∧ s j1 = 1 := by
  subst h5
  obtain ⟨j0, hj0⟩ := h0
  obtain ⟨j1, hj1⟩ := h1
  have hj0C : j0 ≠ C := fun h => by
    rw [h, hC] at hj0
    revert hj0
    decide
  have hj1C : j1 ≠ C := fun h => by
    rw [h, hC] at hj1
    revert hj1
    decide
  have eC : tmf_c1 s C C = 4 := if_pos rfl
  have e0 : tmf_c1 s C j0 = 0 := (if_neg hj0C).trans hj0
  have e1 : tmf_c1 s C j1 = 1 := (if_neg hj1C).trans hj1
  have eD : tmf_c1 s C D = 3 := (if_neg (Ne.symm hCD)).trans hD
  have hall' : ∀ j, tmf_c1 s C j = 0 ∨ tmf_c1 s C j = 1 ∨ tmf_c1 s C j = 3 ∨
      tmf_c1 s C j = 4 := by
    intro j
    by_cases hj : j = C
    · right; right; right
      rw [hj]
      exact eC
    · have e : tmf_c1 s C j = s j := if_neg hj
      rw [e]
      rcases hall j with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  have hv1 := view_eq_ite_four (tmf_c1 s C) 0 1 3 4 hall' ⟨j0, e0⟩ ⟨j1, e1⟩ ⟨D, eD⟩ ⟨C, eC⟩
  have hv0 := view_eq_ite_three s 0 1 3 hall ⟨j0, hj0⟩ ⟨j1, hj1⟩ ⟨C, hC⟩
  obtain ⟨o0, hd0⟩ : ∃ o0 : Bool, dest .none alg s o0 C = 4 := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · refine ⟨true, ?_⟩
      show s C + sign true * (alg.move 5 (view .none s (s C) true)).delta = 4
      rw [hC, hv0, tower5_v3_true, hmv]
      decide
    · refine ⟨false, ?_⟩
      show s C + sign false * (alg.move 5 (view .none s (s C) false)).delta = 4
      rw [hC, hv0, tower5_v3_false, hmv]
      decide
  obtain ⟨bA, hA1, hA4⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay) := by
    rcases hadj with h | h
    · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
    · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩
  obtain ⟨bF, hF2, hF3⟩ : ∃ b : Bool,
      (b = true → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) ∧
      (b = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay) := by
    rcases hfar with h | h
    · exact ⟨true, fun _ => h, fun h' => absurd h' (by decide)⟩
    · exact ⟨false, fun h' => absurd h' (by decide), fun _ => h⟩
  refine ⟨o0, fun j => tmf_o bA bF (tmf_c1 s C j), j0, j1, hd0, ?_, hj0C, hj1C, hj0, hj1⟩
  intro j
  show tmf_c1 s C j + sign (tmf_o bA bF (tmf_c1 s C j)) *
    (alg.move 5 (view .none (tmf_c1 s C) (tmf_c1 s C j) (tmf_o bA bF (tmf_c1 s C j)))).delta =
      tmf_c1 s C j
  rcases hall' j with h | h | h | h <;> rw [h]
  · rw [tmf_o, if_neg (show (0 : ZMod 5) ≠ 1 by decide),
      if_neg (show (0 : ZMod 5) ≠ 3 by decide), if_pos rfl, hv1]
    cases bF
    · rw [tmf_v0f, hF3 rfl]
      decide
    · rw [tmf_v0t, hF2 rfl]
      decide
  · rw [tmf_o, if_pos rfl, hv1]
    cases bA
    · rw [tmf_v1f, hA4 rfl]
      decide
    · rw [tmf_v1t, hA1 rfl]
      decide
  · rw [tmf_o, if_neg (show (3 : ZMod 5) ≠ 1 by decide), if_pos rfl, hv1]
    cases bA
    · rw [Bool.not_false, tmf_v3t, hA4 rfl]
      decide
    · rw [Bool.not_true, tmf_v3f, hA1 rfl]
      decide
  · rw [tmf_o, if_neg (show (4 : ZMod 5) ≠ 1 by decide),
      if_neg (show (4 : ZMod 5) ≠ 3 by decide), if_neg (show (4 : ZMod 5) ≠ 0 by decide), hv1]
    cases bF
    · rw [Bool.not_false, tmf_v4t, hF3 rfl]
      decide
    · rw [Bool.not_true, tmf_v4f, hF2 rfl]
      decide

theorem fiveTower_moveT_towardManyFreeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hfar : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨i0, i0', -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  obtain ⟨C, D, hCD, hC, hD⟩ := hc
  have hk : 0 < alg.robots := Fin.pos C
  obtain ⟨o0, o1, j0, j1, hd0, hd1, hj0C, hj1C, hs0, hs1⟩ :=
    tmf_core h5 alg (w.start alg.robots) hall ⟨i0, hi0⟩ ⟨i1, hi1⟩ C D hCD hC hD h3 hadj hfar
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ C
  have hπ0 : π ⟨0, hk⟩ = C := Equiv.swap_apply_left _ _
  have hz : (⟨0 % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = ⟨0, hk⟩ :=
    Fin.ext (Nat.zero_mod _)
  have eC : tmf_c1 (w.start alg.robots) C C = 4 := if_pos rfl
  refine ⟨{ pos := tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C)
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := fun t j => if t = 0 then o0 else o1 j
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · exact tmf_pos_zero _ _
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    rw [hm]
    by_cases ht : t = 0
    · subst ht
      have hjC : j = C := by rw [hj', hz, hπ0]
      show tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) (0 + 1) j =
        dest .none alg (tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) 0)
          (if (0 : ℕ) = 0 then o0 else o1 j) j
      rw [tmf_pos_succ, tmf_pos_zero, if_pos rfl, hjC, eC]
      exact hd0.symm
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      show tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) (t' + 1 + 1) j =
        dest .none alg (tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) (t' + 1))
          (if t' + 1 = 0 then o0 else o1 j) j
      rw [tmf_pos_succ, tmf_pos_succ, if_neg (Nat.succ_ne_zero _)]
      exact (hd1 j).symm
  · by_cases ht : t = 0
    · subst ht
      have hjC : j ≠ C := fun h => hj (Set.mem_singleton_iff.mpr (by rw [hz, hπ0]; exact h))
      show tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) (0 + 1) j =
        tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) 0 j
      rw [tmf_pos_succ, tmf_pos_zero]
      exact if_neg hjC
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      show tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) (t' + 1 + 1) j =
        tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) (t' + 1) j
      rw [tmf_pos_succ, tmf_pos_succ]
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
    have h01 : tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) t j0 =
        tmf_pos (w.start alg.robots) (tmf_c1 (w.start alg.robots) C) t j1 := hg j0 j1
    rw [tmf_pos_eq _ C t j0 hj0C, tmf_pos_eq _ C t j1 hj1C, hs0, hs1] at h01
    have : Fact (1 < w.n) := ⟨by omega⟩
    exact zero_ne_one h01


end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
