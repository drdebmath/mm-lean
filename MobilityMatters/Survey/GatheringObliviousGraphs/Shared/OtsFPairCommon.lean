module

public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# Shared finite facts on the 5-ring: end and pair views

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3 (5-ring tower start), views `E`, `E'` of the robot on `1` | `otsFPairCommon_end` | PROVED |
| same, pair views from nodes `0` and `4` | `otsFPairCommon_pair` | PROVED |

Shared by `ots_f_end`, `ott_f_end`, `ots_f_pair`, `ott_f_pair` (identical statements before). No survey claim.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- On the 5-ring, the end view from node `1` depends on the orientation. -/
theorem otsFPairCommon_end : ∀ m, m = 5 →
    (∀ z : ZMod m,
      (if ((1 : ZMod m) + sign false * z = 4 ∨ (1 : ZMod m) + sign false * z = 0 ∨
        (1 : ZMod m) + sign false * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((1 : ZMod m) + sign true * z = 4 ∨ (1 : ZMod m) + sign true * z = 0 ∨
        (1 : ZMod m) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) := by
  rintro m rfl
  decide

/-- On the 5-ring, the pair view from node `0` or `4` depends on the orientation. -/
theorem otsFPairCommon_pair : ∀ m, m = 5 →
    (∀ z : ZMod m,
      (if ((0 : ZMod m) + sign false * z = 4 ∨ (0 : ZMod m) + sign false * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((0 : ZMod m) + sign true * z = 4 ∨ (0 : ZMod m) + sign true * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((4 : ZMod m) + sign true * z = 4 ∨ (4 : ZMod m) + sign true * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((4 : ZMod m) + sign false * z = 4 ∨ (4 : ZMod m) + sign false * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 then 1 else 0) := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
