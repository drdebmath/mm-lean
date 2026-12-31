module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyFarCrossLarge
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyFarCrossSmall

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3: case FarCross

Piece of hub task 1436 (`RingRRUC.fiveTower_moveT_towardMany`, via 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots (`0`, `1`) only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (view `V3 = {0,2,3}`) moves.

Four-node views (all nodes but one hole are occupied): `M1 = {0,2,3,4}` (hole at `+1`), `M4 = {0,1,2,3}` (hole at `-1`), `M2 = {0,1,3,4}` (hole at `+2`), `M3 = {0,1,2,4}` (hole at `-2`).  A robot next to the hole sees `M1` or `M4` (the adversary picks by the orientation): `M1`/`fwd` and `M4`/`bwd` step INTO the hole, `M1`/`bwd` and `M4`/`fwd` step OUT (to the far node on its other side).  A robot two steps from the hole sees `M2` or `M3`: `M2`/`fwd` and `M3`/`bwd` step TOWARD the hole, `M2`/`bwd` and `M3`/`fwd` CROSS to the other far node.  The first robot activated on `3` sees the symmetric `V3 = {0,2,3}`, moves (the adversary picks the side), and since two or more robots are on `3` the configuration becomes a four-node one (hole `2` or `4`).

Case of this file: Hole-neighbours can be frozen; far robots always cross between the two far nodes. E.g. after the first robot on `3` moves to `4` (hole `2`, far nodes `0`, `4`), the robots on `0` crossing to `4` empty `0` and give `{1,3,4}`, the start shape `{x, x+1, x+3}` again (x = 3) with new counts, which suggests a recurring-shape adversary. HARD (unbounded team): split further if needed, with an explicit adversary per case.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyFarCross` | proof obligation |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

private theorem farCross_count_ge_two {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n)
    (h : ∃ i j, i ≠ j ∧ c i = p ∧ c j = p) : 2 ≤ count c p := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  have hlarge : ¬ count c p ≤ 1 := by
    intro hsmall
    have hi' : i ∈ Finset.univ.filter (fun r => c r = p) := by simp [hi]
    have hj' : j ∈ Finset.univ.filter (fun r => c r = p) := by simp [hj]
    exact hij (Finset.card_le_one.mp hsmall i hi' j hj')
  omega

theorem fiveTower_moveT_towardManyFarCross (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hadj : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay))
    (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have hZero := farCross_count_ge_two (w.start alg.robots) 0 hn.2.1
  have hThree := farCross_count_ge_two (w.start alg.robots) 3 hc
  have hOne : 0 < count (w.start alg.robots) 1 := by
    obtain ⟨j, hj⟩ := hn.2.2.1
    exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  by_cases ha : 3 ≤ count (w.start alg.robots) 0
  · by_cases hcLarge : 3 ≤ count (w.start alg.robots) 3
    · exact fiveTower_moveT_towardManyFarCrossLarge
        axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 ha hcLarge
    · by_cases hb : 2 ≤ count (w.start alg.robots) 1
      · exact fiveTower_moveT_towardManyFarCrossMultiOneSmallThree
          axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 ha hb (by omega)
      · exact fiveTower_moveT_towardManyFarCrossOneSmallThree
          axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 ha (by omega) (by omega)
  · by_cases hb : 2 ≤ count (w.start alg.robots) 1
    · exact fiveTower_moveT_towardManyFarCrossMultiOneSmallZero
        axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 (by omega) hb
    · by_cases hcLarge : 3 ≤ count (w.start alg.robots) 3
      · exact fiveTower_moveT_towardManyFarCrossOneSmallZero
          axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 (by omega) (by omega) hcLarge
      · exact fiveTower_moveT_towardManyFarCrossExactFive
          axes hm hs ho alg w h5 hn h3 h1 h2 hc hadj hF2 hF3 (by omega) (by omega) (by omega)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
