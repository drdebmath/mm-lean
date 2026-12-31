module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEitoFrSMove
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEitoFrEStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEitoFrWStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEitoFrIStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEitoFrIFwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEitoFrIBwd

@[expose] public section

/-!
# The 5-ring with one hole: forced pair views, the remaining case

Navarra2025Oblivious, Corollary III.1 (pp. 5–6). Piece of hub task #1395 (for #1374) under no
multiplicity detection and round robin.

| Source | Lean | Status |
|---|---|---|
| Cor. III.1, 5-ring, one hole, `k ≥ 5`, only the rules of this case (the move hypotheses of the theorem) | `fiveFour_endInThreeOutForcedRest` | PROVED (this case only) |

The proof is a case split on the rule; the six cases are the theorems of hub tasks 1497–1502.

* the centre view `S = {-1,0,1}` moves: `fiveFour_eitoFr_sMove` (rotation adversary);
* `S` stays, so `V = {0,1,-2}` and `V' = {0,-1,2}` are forced toward each other, and
  `E' = {0,-1,-2}` stays: `fiveFour_eitoFr_eStay`;
* `E'` moves outward and the split view `W = {0,2,-2}` stays: `fiveFour_eitoFr_wStay`;
* `W` moves: by the answer of the interior view `I = {-1,0,1,2}` (`fiveFour_eitoFr_iStay`,
  `fiveFour_eitoFr_iFwd`, `fiveFour_eitoFr_iBwd`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **Forced case, the rest**: `T`, `D` forced toward, `E'` not `bwd`, and the centre view `S`
moves or the split-shape view `V` is forced toward its neighbour. -/
theorem fiveFour_endInThreeOutForcedRest (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hE' : ¬ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hT' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hD : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hD' : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hSV : ¬ (alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay ∧
      ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd ∧
        alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd))) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay
  · obtain ⟨hV, hV'⟩ := not_not.mp (not_and.mp hSV hS)
    cases hEm : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) with
    | bwd => exact absurd hEm hE'
    | stay =>
      exact fiveFour_eitoFr_eStay axes hm hs ho alg w h5 hk hng hc h0 h1 hE' hT hT' hD hD'
        hS hV hV' hEm
    | fwd =>
      by_cases hW : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) = .stay
      · exact fiveFour_eitoFr_wStay axes hm hs ho alg w h5 hk hng hc h0 h1 hE' hT hT' hD hD'
          hS hV hV' hEm hW
      · cases hI : alg.move w.n (fun z => if z = -2 then 0 else 1) with
        | stay =>
          exact fiveFour_eitoFr_iStay axes hm hs ho alg w h5 hk hng hc h0 h1 hE' hT hT' hD hD'
            hS hV hV' hEm hW hI
        | fwd =>
          exact fiveFour_eitoFr_iFwd axes hm hs ho alg w h5 hk hng hc h0 h1 hE' hT hT' hD hD'
            hS hV hV' hEm hW hI
        | bwd =>
          exact fiveFour_eitoFr_iBwd axes hm hs ho alg w h5 hk hng hc h0 h1 hE' hT hT' hD hD'
            hS hV hV' hEm hW hI
  · exact fiveFour_eitoFr_sMove axes hm hs ho alg w h5 hk hng hc h0 h1 hE' hT hT' hD hD' hS

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
