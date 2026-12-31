module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# ASYNC square formation: the rest of a move on a segment (cleanup of task #7053)

If `q` is on the way from `a` to `p`, and `p` is on the way from `a` to `w`, then `p` is on the way
from `q` to `w`. The one proof here replaces the copies `mem_rest` (AsyncSquareClass1 and
AsyncSquareClass3), `rest_mem` (AsyncSquareClass6) and `seg_rest` (AsyncSquareNoStallLow), which
stay as thin applications. No survey row is touched.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) the rest of a move on a segment | `ucf_segment_rest` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation

/-- The rest of a move: if `p` is on the segment from `a` to `w` and `q` on the segment from `a` to
`p`, then `p` is on the segment from `q` to `w`. It holds in every real vector space. -/
theorem ucf_segment_rest {E : Type*} [AddCommGroup E] [Module ℝ E] {a p q w : E}
    (hp : p ∈ segment ℝ a w) (hq : q ∈ segment ℝ a p) : p ∈ segment ℝ q w :=
  mem_segment_iff_wbtw.2 ((mem_segment_iff_wbtw.1 hp).trans_left_right (mem_segment_iff_wbtw.1 hq))

end MobilityMatters.Survey.UniformCircleFormation
