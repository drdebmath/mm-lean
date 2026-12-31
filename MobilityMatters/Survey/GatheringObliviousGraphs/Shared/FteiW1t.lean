module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The view `{0,3,4}` of a robot on `1` in `{0,1,4}` on the 5-ring

Shared helper of the 5-ring tower cases (`ftei_w1t`, `ftes_w1t`, `fmaf_w1t`): a robot on `1`
with orientation `true` in the three consecutive nodes `{4,0,1}` sees the end view `{0,3,4}`.
No survey claim.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, helper | `five_w1t_view_true` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- `{0,3,4}` seen from `1` in `{0,1,4}`, orientation `true`. -/
theorem five_w1t_view_true :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign true * z = 0 ∨ (1 : ZMod 5) + sign true * z = 1 ∨
      (1 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
