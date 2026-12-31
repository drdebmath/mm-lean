module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedOrbit
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacSortedIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfCard
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacEndData
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacQuarters
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarReflect
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacCircleAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolyAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridMul
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankFirst
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinDepthLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinRank
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedGeom

@[expose] public section

/-!
# Target reachability for locked all-SEC sets

Flocchini2017Uniform, §4.1, pp. 22–28. Supporting lemmas for task #1011.

The clockwise order at a common angular cut gives the last-before/first-after argument.
In the Bi-aperiodic singleton case, the two reflected gaps at the singleton are equal, and
their merged gap exceeds π by the SEC deletion criterion.

| Source | Lean name | Status |
| --- | --- | --- |
| Prop. 4.1.16, p. 27 | `lcl_locked_has_nonmovable` | PROVED (now in `AsyncCircleLockedGeom`, same namespace) |
| Prop. 4.1.18, p. 28, exclusion of a singleton | `lcl_bi_singleton_improves` | PROVED (now in `AsyncCircleLockedGeom`) |

Hub task 6477 moved both lemmas, with the private `lca_occupied_target`, `lct_axis_exists_target`,
`lct_transport` and `lct_actual_map`, to `AsyncCircleLockedGeom`, which this module re-exports.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

