module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjInFarStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjInFullStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjInAllToward
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardManyAdjInAllCross

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3: case AdjIn

Piece of hub task 1436 (`RingRRUC.fiveTower_moveT_towardMany`, via 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots (`0`, `1`) only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (view `V3 = {0,2,3}`) moves.

Four-node views (all nodes but one hole are occupied): `M1 = {0,2,3,4}` (hole at `+1`), `M4 = {0,1,2,3}` (hole at `-1`), `M2 = {0,1,3,4}` (hole at `+2`), `M3 = {0,1,2,4}` (hole at `-2`).  A robot next to the hole sees `M1` or `M4` (the adversary picks by the orientation): `M1`/`fwd` and `M4`/`bwd` step INTO the hole, `M1`/`bwd` and `M4`/`fwd` step OUT (to the far node on its other side).  A robot two steps from the hole sees `M2` or `M3`: `M2`/`fwd` and `M3`/`bwd` step TOWARD the hole, `M2`/`bwd` and `M3`/`fwd` CROSS to the other far node.  The first robot activated on `3` sees the symmetric `V3 = {0,2,3}`, moves (the adversary picks the side), and since two or more robots are on `3` the configuration becomes a four-node one (hole `2` or `4`).

Case of this file: Robots next to the hole always move, and the adversary can make them fill the hole (all five nodes then occupied when the mover leaves a tower: the full view `{0,1,2,3,4}` matters, and three-consecutive / two-node views after towers empty). HARD (unbounded team): split further by the full view and the views reached, with an explicit adversary per case.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjIn` | PROVED from the four case lemmas (pending them) |

Assembly (hub task 1539, lane 1, 29 Nov 2026): case split on the rule at the far views
`M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` and the full view `F = {0,1,2,3,4}`, into the subtasks 2028-2031:
`fiveTower_moveT_towardManyAdjInFarStay` (a far robot can be frozen: keep four or five occupied nodes),
`…FullStay` (the full view stays: fill all five nodes in two moves, then nothing moves),
`…AllToward` (every robot always moves, far robots can step toward the hole),
`…AllCross` (every robot always moves, far robots always cross).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

theorem fiveTower_moveT_towardManyAdjIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hin : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hfar : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay
  · exact fiveTower_moveT_towardManyAdjInFarStay axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hin hfar
  by_cases hF : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay
  · exact fiveTower_moveT_towardManyAdjInFullStay axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hin hF
  have hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay := fun h => hfar (Or.inl h)
  have hF3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay := fun h => hfar (Or.inr h)
  by_cases htow : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd
  · exact fiveTower_moveT_towardManyAdjInAllToward axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hin hF hF2 hF3 htow
  have hb2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd := by
    cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0)
    · exact False.elim (hF2 h)
    · exact False.elim (htow (Or.inl h))
    · rfl
  have hf3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd := by
    cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0)
    · exact False.elim (hF3 h)
    · rfl
    · exact False.elim (htow (Or.inr h))
  exact fiveTower_moveT_towardManyAdjInAllCross axes hm hs ho alg w h5 hn h3 h1 h2 hc hA1 hA4 hin hF hb2 hf3

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
