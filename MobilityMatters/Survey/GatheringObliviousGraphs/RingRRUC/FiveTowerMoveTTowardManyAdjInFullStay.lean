module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3, hole-neighbours always move and can step in: case FullStay

Piece of hub task 1539 (`RingRRUC.fiveTower_moveT_towardManyAdjIn`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (`V3 = {0,2,3}`) moves.  Four-node views: `M1 = {0,2,3,4}` / `M4 = {0,1,2,3}` (robot next to the hole; here never stay, and `M1 = fwd` or `M4 = bwd`, so the adversary can make it step INTO the hole), `M2 = {0,1,3,4}` / `M3 = {0,1,2,4}` (robot two steps from the hole: `M2`/`fwd`, `M3`/`bwd` step toward the hole, `M2`/`bwd`, `M3`/`fwd` cross).  Full view `F = {0,1,2,3,4}` (symmetric: the adversary picks the side of a move).

Case of this file: the full view stays.  Suggested adversary: order a robot of `3` first and a robot of `0` second.  The robot of `3` sees `V3` and is sent to `2` (hole `4`, `3` stays occupied); the robot of `0` is next to the hole `4` and is sent into it (`hin`), and `0` stays occupied: all five nodes are occupied, every later activation sees `F` and stays, so the run is frozen with five occupied nodes (closed-form positions; pattern `RingRRUC/FiveTowerFreeze.lean`, `FullTower.lean`).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjInFullStay` | PROVED |

Proof (hub task 2029).  The adversary uses the round-robin order with a robot `C` of `3` first
and a robot `D` of `0` second.  `C` sees `{0,2,3}` (both orientations) and is sent to `2`; another
robot stays on `3`, so the occupied nodes are `{0,1,2,3}` (hole `4`).  `D` is next to the hole
and is sent into it (`M1 = fwd` with orientation `-1`, or `M4 = bwd` with orientation `+1`);
another robot stays on `0`.  All five nodes are occupied from round 2 on, every robot sees the
full view and stays, and the robots on `0` and `1` that never moved keep the run ungathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views of three, four and five occupied nodes -/

/-- With every node of the 5-ring occupied, every robot sees the full view. -/
theorem tfs_viewF {k : ℕ} (c : Fin k → ZMod 5) (hocc : ∀ x, ∃ j, c j = x) (p : ZMod 5)
    (o : Bool) :
    view .none c p o = fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  funext z
  show min (count c (p + sign o * z)) 1 = _
  obtain ⟨j, hj⟩ := hocc (p + sign o * z)
  have hpos : 0 < count c (p + sign o * z) :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hz : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rw [if_pos (hz z)]
  omega

/-- The view of a robot on `0` with orientation `true` (sign `+1`) when its view window is the four nodes `{0,1,2,3}` is the indicator of `{0,1,2,3}` in view coordinates.  No hypotheses; closed by `decide` on `ZMod 5`.  Used in `tfs_core` for the `M4 = bwd` case of the robot `D` stepping into the hole `4`. -/
theorem tfs_w0t :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign true * z = 0 ∨ (0 : ZMod 5) + sign true * z = 1 ∨ (0 : ZMod 5) + sign true * z = 2 ∨ (0 : ZMod 5) + sign true * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- The view of a robot on `0` with orientation `false` (sign `-1`) when its view window is the four nodes `{0,1,2,3}` is the indicator of `{0,2,3,4}` in view coordinates (the mirror image of `tfs_w0t`).  No hypotheses; closed by `decide` on `ZMod 5`.  Used in `tfs_core` for the `M1 = fwd` case of the robot `D` stepping into the hole `4`. -/
theorem tfs_w0f :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign false * z = 0 ∨ (0 : ZMod 5) + sign false * z = 1 ∨ (0 : ZMod 5) + sign false * z = 2 ∨ (0 : ZMod 5) + sign false * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-! ## The run -/

/-- The configuration after the robot `C` has moved from `3` to `2`. -/
def tfs_c1 {n k : ℕ} (s : Fin k → ZMod n) (C : Fin k) : Fin k → ZMod n :=
  fun j => if j = C then 2 else s j

/-- The configuration after the robot `D` has moved from `0` into the hole `4`. -/
def tfs_c2 {n k : ℕ} (s : Fin k → ZMod n) (C D : Fin k) : Fin k → ZMod n :=
  fun j => if j = D then 4 else tfs_c1 s C j

/-- The positions: the start, then `c1`, then `c2` for good. -/
def tfs_pos {n k : ℕ} (s c1 c2 : Fin k → ZMod n) (t : ℕ) : Fin k → ZMod n :=
  if t = 0 then s else if t = 1 then c1 else c2

/-- The position function `tfs_pos s c1 c2` at time `0` is the start configuration `s`. -/
theorem tfs_pos_zero {n k : ℕ} (s c1 c2 : Fin k → ZMod n) : tfs_pos s c1 c2 0 = s := if_pos rfl

/-- The position function `tfs_pos s c1 c2` at time `1` is the configuration `c1` (after the first move). -/
theorem tfs_pos_one {n k : ℕ} (s c1 c2 : Fin k → ZMod n) : tfs_pos s c1 c2 1 = c1 := by
  unfold tfs_pos
  rw [if_neg one_ne_zero, if_pos rfl]

/-- For every time `t ≥ 2` the position function `tfs_pos s c1 c2` is the final configuration `c2` (the frozen run). -/
theorem tfs_pos_late {n k : ℕ} (s c1 c2 : Fin k → ZMod n) (t : ℕ) (ht : 2 ≤ t) :
    tfs_pos s c1 c2 t = c2 := by
  unfold tfs_pos
  rw [if_neg (by omega), if_neg (by omega)]

theorem tfs_pos_eq {n k : ℕ} (s : Fin k → ZMod n) (C D : Fin k) (t : ℕ) (j : Fin k)
    (hjC : j ≠ C) (hjD : j ≠ D) : tfs_pos s (tfs_c1 s C) (tfs_c2 s C D) t j = s j := by
  unfold tfs_pos
  split_ifs
  · rfl
  · exact if_neg hjC
  · show (if j = D then 4 else tfs_c1 s C j) = s j
    rw [if_neg hjD]
    exact if_neg hjC

/-- The steps of the adversary on the numerals of the ring of five nodes. -/
theorem tfs_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (s : Fin alg.robots → ZMod n)
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (C C' D E J : Fin alg.robots) (hCC' : C ≠ C')
    (hDE : D ≠ E) (hC : s C = 3) (hC' : s C' = 3) (hD : s D = 0) (hE : s E = 0) (hJ : s J = 1)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hin : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hF : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ o0 oD : Bool, dest .none alg s o0 C = 2 ∧ dest .none alg (tfs_c1 s C) oD D = 4 ∧
      (∀ o j, dest .none alg (tfs_c2 s C D) o j = tfs_c2 s C D j) ∧
      D ≠ C ∧ E ≠ C ∧ J ≠ C ∧ J ≠ D := by
  subst h5
  have ne : ∀ {a b : Fin alg.robots} {x y : ZMod 5}, s a = x → s b = y → x ≠ y → a ≠ b :=
    fun ha hb hxy h => hxy (by rw [← ha, ← hb, h])
  have hDC : D ≠ C := ne hD hC (by decide)
  have hEC : E ≠ C := ne hE hC (by decide)
  have hJC : J ≠ C := ne hJ hC (by decide)
  have hJD : J ≠ D := ne hJ hD (by decide)
  have hC'D : C' ≠ D := ne hC' hD (by decide)
  have e1C : tfs_c1 s C C = 2 := if_pos rfl
  have e1D : tfs_c1 s C D = 0 := (if_neg hDC).trans hD
  have e1E : tfs_c1 s C E = 0 := (if_neg hEC).trans hE
  have e1J : tfs_c1 s C J = 1 := (if_neg hJC).trans hJ
  have e1C' : tfs_c1 s C C' = 3 := (if_neg (Ne.symm hCC')).trans hC'
  have hall1 : ∀ j, tfs_c1 s C j = 0 ∨ tfs_c1 s C j = 1 ∨ tfs_c1 s C j = 2 ∨
      tfs_c1 s C j = 3 := by
    intro j
    by_cases hj : j = C
    · rw [hj, e1C]
      decide
    · rw [show tfs_c1 s C j = s j from if_neg hj]
      rcases hall j with h | h | h <;> rw [h] <;> decide
  have e2D : tfs_c2 s C D D = 4 := if_pos rfl
  have e2C : tfs_c2 s C D C = 2 := (if_neg (Ne.symm hDC)).trans e1C
  have e2E : tfs_c2 s C D E = 0 := (if_neg (Ne.symm hDE)).trans e1E
  have e2J : tfs_c2 s C D J = 1 := (if_neg hJD).trans e1J
  have e2C' : tfs_c2 s C D C' = 3 := (if_neg hC'D).trans e1C'
  have hocc2 : ∀ x : ZMod 5, ∃ j, tfs_c2 s C D j = x := by
    intro x
    have hx : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases hx x with rfl | rfl | rfl | rfl | rfl
    exacts [⟨E, e2E⟩, ⟨J, e2J⟩, ⟨C, e2C⟩, ⟨C', e2C'⟩, ⟨D, e2D⟩]
  have hv0 := view_eq_ite_three s 0 1 3 hall ⟨D, hD⟩ ⟨J, hJ⟩ ⟨C, hC⟩
  have hv1 := view_eq_ite_four (tfs_c1 s C) 0 1 2 3 hall1 ⟨D, e1D⟩ ⟨J, e1J⟩ ⟨C, e1C⟩ ⟨C', e1C'⟩
  obtain ⟨o0, hd0⟩ : ∃ o0 : Bool, dest .none alg s o0 C = 2 := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · refine ⟨false, ?_⟩
      show s C + sign false * (alg.move 5 (view .none s (s C) false)).delta = 2
      rw [hC, hv0, tower5_v3_false, hmv]
      decide
    · refine ⟨true, ?_⟩
      show s C + sign true * (alg.move 5 (view .none s (s C) true)).delta = 2
      rw [hC, hv0, tower5_v3_true, hmv]
      decide
  obtain ⟨oD, hdD⟩ : ∃ o : Bool, dest .none alg (tfs_c1 s C) o D = 4 := by
    rcases hin with h | h
    · refine ⟨false, ?_⟩
      show tfs_c1 s C D + sign false *
        (alg.move 5 (view .none (tfs_c1 s C) (tfs_c1 s C D) false)).delta = 4
      rw [e1D, hv1, tfs_w0f, h]
      decide
    · refine ⟨true, ?_⟩
      show tfs_c1 s C D + sign true *
        (alg.move 5 (view .none (tfs_c1 s C) (tfs_c1 s C D) true)).delta = 4
      rw [e1D, hv1, tfs_w0t, h]
      decide
  refine ⟨o0, oD, hd0, hdD, ?_, hDC, hEC, hJC, hJD⟩
  intro o j
  show tfs_c2 s C D j + sign o *
    (alg.move 5 (view .none (tfs_c2 s C D) (tfs_c2 s C D j) o)).delta = tfs_c2 s C D j
  rw [tfs_viewF _ hocc2, hF]
  show _ + _ * (0 : ZMod 5) = _
  rw [mul_zero, add_zero]


theorem fiveTower_moveT_towardManyAdjInFullStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hin : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hF : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨D, E, hDE, hD, hE⟩, ⟨J, hJ⟩, -⟩ := hn
  obtain ⟨C, C', hCC', hC, hC'⟩ := hc
  obtain ⟨o0, oD, hd0, hdD, hd2, hDC, hEC, hJC, hJD⟩ :=
    tfs_core h5 alg (w.start alg.robots) hall C C' D E J hCC' hDE hC hC' hD hE hJ h3 hin hF
  have hk2 : 1 < alg.robots := by
    have := C.isLt
    have := D.isLt
    have hne : D.val ≠ C.val := fun h => hDC (Fin.ext h)
    omega
  have hk : 0 < alg.robots := by omega
  obtain ⟨π, hπ0, hπ1⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      π ⟨0, hk⟩ = C ∧ π ⟨1, hk2⟩ = D := by
    have h01 : (⟨0, hk⟩ : Fin alg.robots) ≠ ⟨1, hk2⟩ := fun h => by
      have := congrArg Fin.val h
      simp at this
    have h0σ : (⟨0, hk⟩ : Fin alg.robots) ≠ Equiv.swap ⟨0, hk⟩ C D := fun h => hDC (by
      have := congrArg (Equiv.swap ⟨0, hk⟩ C) h
      rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
      exact this.symm)
    refine ⟨Equiv.swap ⟨0, hk⟩ C * Equiv.swap ⟨1, hk2⟩ (Equiv.swap ⟨0, hk⟩ C D), ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h0σ, Equiv.swap_apply_left]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  have hz0 : (⟨0 % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = ⟨0, hk⟩ :=
    Fin.ext (Nat.zero_mod _)
  have hz1 : (⟨1 % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = ⟨1, hk2⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hk2)
  have eC : tfs_c1 (w.start alg.robots) C C = 2 := if_pos rfl
  have eD : tfs_c2 (w.start alg.robots) C D D = 4 := if_pos rfl
  refine ⟨{ pos := tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D)
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := fun t j => if t = 0 then o0 else if t = 1 then oD else true
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · exact tfs_pos_zero _ _ _
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    rw [hm]
    by_cases ht0 : t = 0
    · subst ht0
      have hjC : j = C := by rw [hj', hz0, hπ0]
      show tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) 1 j =
        dest .none alg (tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) 0) (if (0 : ℕ) = 0 then o0 else if (0 : ℕ) = 1 then oD else true) j
      rw [tfs_pos_one, tfs_pos_zero, if_pos rfl, hjC, eC]
      exact hd0.symm
    by_cases ht1 : t = 1
    · subst ht1
      have hjD : j = D := by rw [hj', hz1, hπ1]
      show tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) 2 j =
        dest .none alg (tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) 1) (if (1 : ℕ) = 0 then o0 else if (1 : ℕ) = 1 then oD else true) j
      rw [tfs_pos_late _ _ _ 2 le_rfl, tfs_pos_one, if_neg one_ne_zero, if_pos rfl, hjD, eD]
      exact hdD.symm
    show tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) (t + 1) j =
      dest .none alg (tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) t) (if t = 0 then o0 else if t = 1 then oD else true) j
    rw [tfs_pos_late _ _ _ (t + 1) (by omega), tfs_pos_late _ _ _ t (by omega)]
    exact (hd2 _ j).symm
  · by_cases ht0 : t = 0
    · subst ht0
      have hjC : j ≠ C := fun h => hj (Set.mem_singleton_iff.mpr (by rw [hz0, hπ0]; exact h))
      show tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) 1 j = tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) 0 j
      rw [tfs_pos_one, tfs_pos_zero]
      exact if_neg hjC
    by_cases ht1 : t = 1
    · subst ht1
      have hjD : j ≠ D := fun h => hj (Set.mem_singleton_iff.mpr (by rw [hz1, hπ1]; exact h))
      show tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) 2 j = tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) 1 j
      rw [tfs_pos_late _ _ _ 2 le_rfl, tfs_pos_one]
      exact if_neg hjD
    show tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) (t + 1) j = tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) t j
    rw [tfs_pos_late _ _ _ (t + 1) (by omega), tfs_pos_late _ _ _ t (by omega)]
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
    have hEJ : tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) t E = tfs_pos (w.start alg.robots) (tfs_c1 (w.start alg.robots) C) (tfs_c2 (w.start alg.robots) C D) t J := hg E J
    rw [tfs_pos_eq _ C D t E hEC (Ne.symm hDE), tfs_pos_eq _ C D t J hJC hJD, hE, hJ] at hEJ
    have : Fact (1 < w.n) := ⟨by omega⟩
    exact zero_ne_one hEJ


end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
