module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The view `M4 = {0,1,2,3}` of a robot on `3` in `{0,1,3,4}` on the 5-ring

Shared helper of the 5-ring tower cases (`ftei_m4`, `ftes_m4`, `fmaf_m4`, `tmf_v3t`): a robot on `3`
with orientation `true` in the four-node configuration `{0,1,3,4}` (hole `2`) sees `M4`.
No survey claim.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, helper | `five_m4_view_true` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- `M4` seen from `3` in `{0,1,3,4}`, orientation `true`. -/
theorem five_m4_view_true :
    (fun z : ZMod 5 => if ((3 : ZMod 5) + sign true * z = 0 ∨ (3 : ZMod 5) + sign true * z = 1 ∨
      (3 : ZMod 5) + sign true * z = 3 ∨ (3 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
