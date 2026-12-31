module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoBwdTIsoStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoBwdTIsoMoveFree
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoBwdTIsoMoveToward

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out: I' bwd, pair robots step toward each other

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_esmoBwdT` → PROVED (proof piece; the case of the 5-ring stated in the brief).
Proof piece of hub task #1397 (`fiveFour_endStayMiddleOut`, the 5-ring with one hole, endpoint view
`hole at -1` stays, inner view `hole at -2` steps back to its nearer endpoint), under no multiplicity
detection and round robin.  The other-orientation inner view moves to the other inner node; neither pair view stays and one steps onto the partner.

**Assembly (hub task 1476).**  Case split on the isolated view `Vi = {0,2,3}` of the split
configuration `{x, x+1, x+3}` and on the pair views `P1 = {0,1,3}`, `P2 = {0,2,4}`:

| case | Lean | hub | status |
|---|---|---|---|
| `Vi` stays | `fiveFour_esmoBwdT_isoStay` | 1596 | PROVED |
| `Vi` moves, pair free (`P1 = P2 ≠ stay`) | `fiveFour_esmoBwdT_isoMoveFree` | 1597 | PROVED |
| `Vi` moves, pair only toward (`P1 = fwd`, `P2 = bwd`) | `fiveFour_esmoBwdT_isoMoveToward` | 1598 | PROVED |

Status of `fiveFour_esmoBwdT`: PROVED; the case analysis is complete and the three pieces are
proved with standard axioms only.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The other-orientation inner view moves to the other inner node; neither pair view stays and one steps onto the partner. -/
theorem fiveFour_esmoBwdT (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .bwd)
    (hS : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hT : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hV : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay
  · exact fiveFour_esmoBwdT_isoStay axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hS hT hV
  obtain ⟨hF, hns⟩ | ⟨hP1, hP2⟩ :
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) =
          alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
        alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ≠ .stay) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∧
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) := by
    revert hS hT
    generalize alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = a
    generalize alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = b
    cases a <;> cases b <;> decide
  · exact fiveFour_esmoBwdT_isoMoveFree axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hV hF hns
  · exact fiveFour_esmoBwdT_isoMoveToward axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hV hP1 hP2

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
