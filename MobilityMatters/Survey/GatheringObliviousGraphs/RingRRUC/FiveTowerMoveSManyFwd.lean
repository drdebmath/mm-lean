module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdEnd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdEStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdHole
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyFwdRest

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case ManyFwd

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: two or more robots on `3`; `F1` (hole right behind) moves forward, away from the hole.
After the first robot on `3` moves (to `4`, say), the occupied nodes are three consecutive nodes
`4, 0, 1` (one robot on `3`: centre view `S = {-1,0,1}` on `0`, end views `E = {0,1,2}` /
`E' = {0,-1,-2}` on `4` and `1`) or four nodes with hole `2` (two or more on `3`: every robot
sees the hole behind it at distance one, `F1`, or two, `F2`, in a suitable frame).
WARNING: the sibling from-start theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be
chained after a prefix, because the round-robin order is fixed from round 0: build the
adversary directly (closed-form positions plus an invariant, as in `RingRRUC/FullTower.lean`,
`RingRRUC/FiveTowerToggle.lean`), or prove a continuation lemma here.  Helpers proved in
`RingRRUC/FiveTowerMoveS.lean` (`mvs_view`, `mvs_stay_of`, `mvsSched_allows`, `mvs_oneMove`,
`mvs_to4`) show the pattern; copy what you need (do not import that file: it imports this one).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Proof (hub task 1432): case split on the rule's answers on the four-node views `F1' = {z ≠ 1}`,
`F2 = {z ≠ -2}`, `F2' = {z ≠ 2}`, one piece each (hub 1522-1525): an inner robot can reach its end
(`End`); an end robot can stay (`EStay`); an end robot can enter the hole and an inner robot can stay
(`Hole`); the rest (`Rest`, which needs three-consecutive states: an exhaustive search shows no adversary
confined to tower and four-node states exists there). -/

/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: ManyFwd**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyFwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hE : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd ∨
      alg.move w.n (fun z => if z = 2 then 0 else 1) = .fwd
  · exact fiveTowerMoveS_manyFwd_end axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hE
  by_cases hES : alg.move w.n (fun z => if z = 1 then 0 else 1) = .stay
  · exact fiveTowerMoveS_manyFwd_endStay axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hES
  by_cases hH : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd ∧
      (alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay ∨
        alg.move w.n (fun z => if z = 2 then 0 else 1) = .stay)
  · exact fiveTowerMoveS_manyFwd_hole axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hH.1 hH.2
  refine fiveTowerMoveS_manyFwd_rest axes hm hs ho alg w h5 hn h3 hS hc2 hF1
    (not_or.mp hE) hES ?_
  intro hf
  exact not_or.mp (fun h => hH ⟨hf, h⟩)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
