module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSMoveInMany
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSMoveInOneTStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSMoveInOneTToward
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSOneSMoveInOneTAway

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSMoveIn

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: one robot on `3`; a centre robot moves; end robots never stay, and can be sent inward.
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
Assembly (hub task 1428, 25 Nov 2026): a search over adversaries (every order, `a ≤ 5` robots on `0`,
`b ≤ 4` on `1`) found that for `b ≥ 2` the views `V1`/`V2`, `V3`, `S`, `E`, `E'` suffice, while for
`b = 1` the adversary must pass through two adjacent occupied nodes, where the rule's answers on
`T = {0,1}`, `T' = {0,-1}` matter.  The proof splits exhaustively into the pieces
`fiveTowerMoveS_oneSMoveIn_many` (`b ≥ 2`, hub 1509), `_oneTStay` (`T` or `T'` stays, 1510),
`_oneTToward` (both move, one toward the other node, 1511), `_oneTAway` (`T` bwd, `T'` fwd, 1512).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case OneSMoveIn | `fiveTowerMoveS_oneSMoveIn` | PROVED from the four pieces (pending hub 1509-1512) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: OneSMoveIn**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSMoveIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSm : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay) (hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hb : ∃ i j, i ≠ j ∧ w.start alg.robots i = 1 ∧ w.start alg.robots j = 1
  · exact fiveTowerMoveS_oneSMoveIn_many axes hm hs ho alg w h5 hn h3 hS hc1 hSm hE hE' hIn hb
  have hb1 : ∀ i j, w.start alg.robots i = 1 → w.start alg.robots j = 1 → i = j := by
    intro i j hi hj
    by_contra hij
    exact hb ⟨i, j, hij, hi, hj⟩
  by_cases hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .stay
  · exact fiveTowerMoveS_oneSMoveIn_oneTStay axes hm hs ho alg w h5 hn h3 hS hc1 hSm hE hE' hIn hb1 hT
  have hT' : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) ≠ .stay ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) ≠ .stay := not_or.mp hT
  by_cases hTw : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd
  · exact fiveTowerMoveS_oneSMoveIn_oneTToward axes hm hs ho alg w h5 hn h3 hS hc1 hSm hE hE' hIn hb1 hT' hTw
  · obtain ⟨hT1, hT2⟩ := hT'
    obtain ⟨hw1, hw2⟩ := not_or.mp hTw
    refine fiveTowerMoveS_oneSMoveIn_oneTAway axes hm hs ho alg w h5 hn h3 hS hc1 hSm hE hE' hIn hb1 ⟨?_, ?_⟩
    · cases h : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) <;> simp_all
    · cases h : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) <;> simp_all

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
