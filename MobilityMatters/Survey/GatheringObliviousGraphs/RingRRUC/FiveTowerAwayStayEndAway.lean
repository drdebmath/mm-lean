module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayStayFreeze
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayStayDistFreeze
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayStayDistIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayStayDistOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayInAdjFreeze
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayInAdjIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayInAdjOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayOutCtrStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayStayEndAwayOutCtrMove

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, the pair robots step away: case EndAway

Piece of hub task 1401 (`RingRRUC.fiveTower_awayStay`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` stays (the robot on `3`, and any robot later seeing `V3`, does not move).
Case: an end robot must move and can only move away from the hole (to the inner node on its side); an inner robot can stay.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

private theorem awayStayEndAway_moveCases (p q : Move) :
    (p = .stay ∨ q = .stay) ∨ (p = .fwd ∨ q = .bwd) ∨ (p = .bwd ∧ q = .fwd) := by
  cases p <;> cases q <;> decide

/-- **The 5-ring tower start, the robot on 3 stays, the pair robots step away: EndAway** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_awayStay_endAway
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases awayStayEndAway_moveCases
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0))
      (alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0))
    with hStay | hIn | hOut
  · by_cases hCentre : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay
    · exact fiveTower_awayStay_endAway_StayFreeze axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2
        hIs hStay hCentre
    · rcases awayStayEndAway_moveCases
          (alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0))
          (alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0))
        with hFreeze | hToward | hAway
      · exact fiveTower_awayStay_endAway_StayDistFreeze axes hm hs ho alg w h5 hn h3 h1 h2 hE1
          hE2 hIs hStay hCentre hFreeze
      · exact fiveTower_awayStay_endAway_StayDistIn axes hm hs ho alg w h5 hn h3 h1 h2 hE1
          hE2 hIs hStay hCentre hToward
      · exact fiveTower_awayStay_endAway_StayDistOut axes hm hs ho alg w h5 hn h3 h1 h2 hE1
          hE2 hIs hStay hCentre hAway
  · rcases awayStayEndAway_moveCases
        (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0))
        (alg.move w.n (fun z => if z = 0 ∨ z = 4 then 1 else 0))
      with hFreeze | hToward | hAway
    · exact fiveTower_awayStay_endAway_InAdjFreeze axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2
        hIs hIn hFreeze
    · apply fiveTower_awayStay_endAway_InAdjIn axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2
        hIs hIn <;> assumption
    · exact fiveTower_awayStay_endAway_InAdjOut axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2
        hIs hIn hAway
  · by_cases hCentre : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay
    · apply fiveTower_awayStay_endAway_OutCtrStay axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2
        hIs hOut <;> assumption
    · apply fiveTower_awayStay_endAway_OutCtrMove axes hm hs ho alg w h5 hn h3 h1 h2 hE1 hE2
        hIs hOut <;> assumption

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
