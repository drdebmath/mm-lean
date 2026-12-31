module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTFree
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardOne
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveTTowardMany

@[expose] public section

/-!
# The 5-ring tower start: the robot on 3 moves, the pair robots cannot stay but may move to the partner

Piece of hub task 1375 (`RingRRUC.fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5;
k = 4 repaired by `RingRRFive.no_rule_gathers_five_four`).  Normalised start on the 5-ring: every
robot on `0`, `1` or `3`, at least two robots on `0` (the tower), at least one on `1` and on `3`
(`k ≥ 4`, any team).  No multiplicity detection.  Views (frame `z`, node `p + sign o * z`):
`V1 = {0,1,3}` (a robot of the pair `0, 1` whose partner is at `+1`), `V2 = {0,2,4}` (partner at
`-1`), `V3 = {0,2,3}` (the robot on `3`; symmetric, so the adversary picks the side of a move).
For a robot of the pair, `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and
`V2`/`fwd` move away (to the empty neighbour).
Hard case (unbounded team).

**Assembly (hub task 1403, 25 Nov 2026).**  With `move V1, move V2 ≠ stay` and a move toward the partner
available, either both pair moves are available (`move V1 = move V2`) or only the move toward the partner
(`move V1 = fwd`, `move V2 = bwd`); the latter splits on the number of robots on `3`.

| case | Lean | hub | status |
|---|---|---|---|
| pair robots free | `fiveTower_moveT_free` | 1434 | proved |
| only toward, one robot on `3` | `fiveTower_moveT_towardOne` | 1435 | proved |
| only toward, two or more on `3` | `fiveTower_moveT_towardMany` | 1436 | proved |

Status of `fiveTower_moveT`: PROVED (the three pieces are proved; standard axioms only).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **The 5-ring tower start: the robot on 3 moves, the pair robots cannot stay but may move to the partner** ([Navarra2025Oblivious] Theorem III.3). The robot on `3` moves. -/
theorem fiveTower_moveT (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hT : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hF, hns⟩ | ⟨h1, h2⟩ :
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) =
          alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
        alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ≠ .stay) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∧
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) := by
    revert hS hT
    generalize alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = a
    generalize alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = b
    cases a <;> cases b <;> decide
  · exact fiveTower_moveT_free axes hm hs ho alg w h5 hn h3 hF hns
  · by_cases hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3
    · exact fiveTower_moveT_towardMany axes hm hs ho alg w h5 hn h3 h1 h2 hc
    · refine fiveTower_moveT_towardOne axes hm hs ho alg w h5 hn h3 h1 h2 (fun i j hi hj => ?_)
      by_contra hij
      exact hc ⟨i, j, hij, hi, hj⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
