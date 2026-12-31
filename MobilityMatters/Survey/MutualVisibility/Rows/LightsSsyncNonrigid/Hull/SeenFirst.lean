module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.SeenFirstCommon

@[expose] public section

/-!
# hullProg (hub task #1844): every robot is seen or hidden behind a seen robot

Status: PROVED (`seen_first : Program.SeenFirstStmt`; hub task #1920). The robot `j'` is the one
nearest to `c i` among the robots `l ≠ i` on the segment `(c i, c j]`; a robot strictly between
`c i` and `c j'` would be on that segment and nearer.

| source | Lean name | status |
|---|---|---|
| every robot is seen, or hidden behind a seen robot in the same direction (new program, #1844) | `seen_first` | PROVED (thin application of `Shared.seen_first_common`, #6761) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.SeenFirst

open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- A point of the open segment from `x` to `y` is `x + b • (y - x)` with `0 < b < 1`. -/
theorem openSegment_sub {x y z : MobilityMatters.Plane.P} (h : z ∈ openSegment ℝ x y) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ z - x = b • (y - x) :=
  MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common h

theorem seen_first : SeenFirstStmt :=
  MobilityMatters.Survey.MutualVisibility.Shared.seen_first_common

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.SeenFirst
