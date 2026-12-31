module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourIStaySingletonCorner
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourIStaySingletonEndpoints
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourIStayOneEndpointOppositeInteriorSingleton
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourIStayOneEndpointBothInteriorsRepeated
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourIStayRepeatedEndpointsSingletonInteriors
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourIStayRepeatedEndpointsOneInteriorSingleton
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourIStayAllRepeated

@[expose] public section

/-!
# The 5-ring with one hole, forced pair views: `W` moves, `I` answers `stay`

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), the case of the rule answers listed in the theorem (`I` stays) | `fiveFour_eitoFr_iStay` | PROVED (this case only) |
| Navarra2025Oblivious, Corollary III.1, every rule | not in this file | NOT STATED here |

Piece of hub task #1421 (for #1395, #1374) under no multiplicity detection and round robin.
The occupied nodes are classified by which have one robot, identifying mirror cases by
the sign of the offsets from the hole. Each branch supplies its own fixed cyclic order.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Classify the singleton fibers, with reflected profiles in the order used below. -/
private theorem fiveFour_iStay_profiles (a b c d : Prop) :
    (c ∧ d) ∨
    (b ∧ a) ∨
    (a ∧ ¬ b ∧ ¬ c ∧ d) ∨
    (¬ a ∧ b ∧ ¬ c ∧ d) ∨
    (¬ d ∧ c ∧ ¬ b ∧ a) ∨
    (¬ a ∧ ¬ b ∧ ¬ c ∧ d) ∨
    (¬ d ∧ ¬ c ∧ ¬ b ∧ a) ∨
    (¬ a ∧ b ∧ c ∧ ¬ d) ∨
    (¬ a ∧ ¬ b ∧ c ∧ ¬ d) ∨
    (¬ d ∧ ¬ c ∧ b ∧ ¬ a) ∨
    (¬ a ∧ ¬ b ∧ ¬ c ∧ ¬ d) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp [ha, hb, hc, hd]

/-- **Forced case, `S` stays, `V` forced, `E'` → `fwd`, `W` moves, and the interior four-node view
`I = {-1,0,1,2}` (hole at `-2`) answers `stay`.** -/
theorem fiveFour_eitoFr_iStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hV' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)
    (hEf : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    (hW : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hI : alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn, start⟩ := w
  change n = 5 at h5
  subst n
  obtain ⟨y, hh, hpop⟩ := hc
  let single (d : ZMod 5) : Prop :=
    Set.Subsingleton {j : Fin alg.robots | start alg.robots j = y + d}
  have st : (sign true : ZMod 5) = 1 := rfl
  have sf1 : (sign false : ZMod 5) * 1 = 4 := by decide
  have sf2 : (sign false : ZMod 5) * 2 = 3 := by decide
  have sf3 : (sign false : ZMod 5) * 3 = 2 := by decide
  have sf4 : (sign false : ZMod 5) * 4 = 1 := by decide
  have profiles := fiveFour_iStay_profiles (single 1) (single 2) (single 3) (single 4)
  rcases profiles with
    ⟨fiber3, fiber4⟩ |
    ⟨fiber2, fiber1⟩ |
    ⟨fiber1, fiber2, fiber3, fiber4⟩ |
    ⟨fiber1, fiber2, fiber3, fiber4⟩ |
    ⟨fiber4, fiber3, fiber2, fiber1⟩ |
    ⟨fiber1, fiber2, fiber3, fiber4⟩ |
    ⟨fiber4, fiber3, fiber2, fiber1⟩ |
    ⟨fiber1, fiber2, fiber3, fiber4⟩ |
    ⟨fiber1, fiber2, fiber3, fiber4⟩ |
    ⟨fiber4, fiber3, fiber2, fiber1⟩ |
    ⟨fiber1, fiber2, fiber3, fiber4⟩
  · refine fiveFour_iStaySingletonCorner axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y true hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_
    · simpa only [st, one_mul] using fiber3
    · simpa only [st, one_mul] using fiber4
  · refine fiveFour_iStaySingletonCorner axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y false hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_
    · simpa only [sf3] using fiber2
    · simpa only [sf4] using fiber1
  · refine fiveFour_iStaySingletonEndpoints axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y true hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [st, one_mul] using fiber1
    · simpa only [st, one_mul] using fiber2
    · simpa only [st, one_mul] using fiber3
    · simpa only [st, one_mul] using fiber4
  · refine fiveFour_iStayOneEndpointOppositeInteriorSingleton axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y true hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [st, one_mul] using fiber1
    · simpa only [st, one_mul] using fiber2
    · simpa only [st, one_mul] using fiber3
    · simpa only [st, one_mul] using fiber4
  · refine fiveFour_iStayOneEndpointOppositeInteriorSingleton axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y false hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [sf1] using fiber4
    · simpa only [sf2] using fiber3
    · simpa only [sf3] using fiber2
    · simpa only [sf4] using fiber1
  · refine fiveFour_iStayOneEndpointBothInteriorsRepeated axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y true hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [st, one_mul] using fiber1
    · simpa only [st, one_mul] using fiber2
    · simpa only [st, one_mul] using fiber3
    · simpa only [st, one_mul] using fiber4
  · refine fiveFour_iStayOneEndpointBothInteriorsRepeated axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y false hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [sf1] using fiber4
    · simpa only [sf2] using fiber3
    · simpa only [sf3] using fiber2
    · simpa only [sf4] using fiber1
  · refine fiveFour_iStayRepeatedEndpointsSingletonInteriors axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y true hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [st, one_mul] using fiber1
    · simpa only [st, one_mul] using fiber2
    · simpa only [st, one_mul] using fiber3
    · simpa only [st, one_mul] using fiber4
  · refine fiveFour_iStayRepeatedEndpointsOneInteriorSingleton axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y true hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [st, one_mul] using fiber1
    · simpa only [st, one_mul] using fiber2
    · simpa only [st, one_mul] using fiber3
    · simpa only [st, one_mul] using fiber4
  · refine fiveFour_iStayRepeatedEndpointsOneInteriorSingleton axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y false hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [sf1] using fiber4
    · simpa only [sf2] using fiber3
    · simpa only [sf3] using fiber2
    · simpa only [sf4] using fiber1
  · refine fiveFour_iStayAllRepeated axes hm hs ho alg ⟨5, hn, start⟩ rfl hk
      y true hh hpop h0 h1 hT hT' hD hD' hS hV hV' hEf hW hI ?_ ?_ ?_ ?_
    · simpa only [st, one_mul] using fiber1
    · simpa only [st, one_mul] using fiber2
    · simpa only [st, one_mul] using fiber3
    · simpa only [st, one_mul] using fiber4

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
