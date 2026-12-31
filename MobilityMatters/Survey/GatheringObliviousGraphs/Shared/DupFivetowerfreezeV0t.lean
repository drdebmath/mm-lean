module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared views of the 5-ring tower start (`{0, 1, 3}` occupied)

One copy of the four view identities proved separately in `RingRRUC/FiveTowerFreeze.lean`
(`fiveTowerFreeze_v0t` ...) and `RingRRUC/FiveTowerToggle.lean` (`tg_v0t` ...).

| source | Lean name | status |
|---|---|---|
| helper of [Navarra2025Oblivious] Thm III.3, p.5 | `dup_v0t`, `dup_v0f`, `dup_v1t`, `dup_v1f` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- View of a robot on node `0` of the 5-ring with orientation `true`, occupied nodes `{0, 1, 3}`. Proved by `decide` on `ZMod 5`. -/
theorem dup_v0t :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign true * z = 0 ∨ (0 : ZMod 5) + sign true * z = 1 ∨
      (0 : ZMod 5) + sign true * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on node `0` of the 5-ring with orientation `false`, occupied nodes `{0, 1, 3}`. Proved by `decide` on `ZMod 5`. -/
theorem dup_v0f :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign false * z = 0 ∨ (0 : ZMod 5) + sign false * z = 1 ∨
      (0 : ZMod 5) + sign false * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on node `1` of the 5-ring with orientation `true`, occupied nodes `{0, 1, 3}`. Proved by `decide` on `ZMod 5`. -/
theorem dup_v1t :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign true * z = 0 ∨ (1 : ZMod 5) + sign true * z = 1 ∨
      (1 : ZMod 5) + sign true * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on node `1` of the 5-ring with orientation `false`, occupied nodes `{0, 1, 3}`. Proved by `decide` on `ZMod 5`. -/
theorem dup_v1f :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign false * z = 0 ∨ (1 : ZMod 5) + sign false * z = 1 ∨
      (1 : ZMod 5) + sign false * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
