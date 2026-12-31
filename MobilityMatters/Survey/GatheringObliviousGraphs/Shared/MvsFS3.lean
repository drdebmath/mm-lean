module

public import MobilityMatters.Assemble.ObliviousGraphGathering

@[expose] public section

/-!
# Shared finite fact on the 5-ring: the view of the robot on node `3`

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3 (5-ring tower start), view `V3 = {0,2,3}` | `mvsFS3_core` | PROVED |

The robot on `3`, in either frame, sees the occupied nodes `0, 1, 3` as `{0, 2, 3}`.
Shared by `mvs_f_s3`, `ots_f_s3`, `ott_f_s3` (identical statements before).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- On the 5-ring, the nodes `0,1,3` seen from node `3` in frame `o` form `{0,2,3}`. -/
theorem mvsFS3_core : ∀ m, m = 5 → ∀ (o : Bool) (z : ZMod m),
    (if ((3 : ZMod m) + sign o * z = 0 ∨ (3 : ZMod m) + sign o * z = 1 ∨
      (3 : ZMod m) + sign o * z = 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  rintro m rfl
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
