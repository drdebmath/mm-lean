module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutToward
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutFreeze
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutEndOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutMidMove
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjOutEndIn

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3: case AdjOut

Piece of hub task 1436 (`RingRRUC.fiveTower_moveT_towardMany`, via 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots (`0`, `1`) only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (view `V3 = {0,2,3}`) moves.

Four-node views (all nodes but one hole are occupied): `M1 = {0,2,3,4}` (hole at `+1`), `M4 = {0,1,2,3}` (hole at `-1`), `M2 = {0,1,3,4}` (hole at `+2`), `M3 = {0,1,2,4}` (hole at `-2`).  A robot next to the hole sees `M1` or `M4` (the adversary picks by the orientation): `M1`/`fwd` and `M4`/`bwd` step INTO the hole, `M1`/`bwd` and `M4`/`fwd` step OUT (to the far node on its other side).  A robot two steps from the hole sees `M2` or `M3`: `M2`/`fwd` and `M3`/`bwd` step TOWARD the hole, `M2`/`bwd` and `M3`/`fwd` CROSS to the other far node.  The first robot activated on `3` sees the symmetric `V3 = {0,2,3}`, moves (the adversary picks the side), and since two or more robots are on `3` the configuration becomes a four-node one (hole `2` or `4`).

Case of this file: Robots next to the hole always step away from it (to the far node beside them), so the two hole-neighbours drain into the two far nodes; when a neighbour node empties the configuration has three nodes ({x, x+1, x+3}-type or three consecutive) or two adjacent nodes, so the adversary depends on those views and on `M2`/`M3`. HARD (unbounded team): split further by those rule values, with an explicit adversary per case.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOut` | proof obligation |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

theorem fiveTower_moveT_towardManyAdjOut (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases htw : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd
  · exact fiveTower_moveT_towardManyAdjOutToward axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 htw
  have hM2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .fwd := fun h => htw (Or.inl h)
  have hM3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .bwd := fun h => htw (Or.inr h)
  by_cases hout : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd
  · exact fiveTower_moveT_towardManyAdjOutEndOut axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hM2 hM3 hout
  have hE12 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .bwd := fun h => hout (Or.inl h)
  have hE34 : alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .fwd := fun h => hout (Or.inr h)
  by_cases hst : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay
  · by_cases hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay
    · exact fiveTower_moveT_towardManyAdjOutFreeze axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hmid hst
    · exact fiveTower_moveT_towardManyAdjOutMidMove axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hM2 hM3 hE12 hE34 hst hmid
  · have hf12 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd := by
      cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0)
      · exact False.elim (hst (Or.inl h))
      · rfl
      · exact False.elim (hE12 h)
    have hb34 : alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd := by
      cases h : alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0)
      · exact False.elim (hst (Or.inr h))
      · exact False.elim (hE34 h)
      · rfl
    exact fiveTower_moveT_towardManyAdjOutEndIn axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hM2 hM3 hf12 hb34

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
