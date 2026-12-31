module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import Mathlib.Analysis.Convex.StrictConvexSpace

@[expose] public section

/-!
# Shared helper: interior of `SED/3` between two points of the closed disk

| Source | Lean name | Status |
| --- | --- | --- |
| geometry (strict convexity of the closed disk `SED/3`) | `MobilityMatters.Survey.UniformCircleFormation.Shared.int3_between_shared` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Shared

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

noncomputable section

/-- A point strictly inside a segment with both ends in the closed disk `SED/3` is in its
interior. -/
theorem int3_between_shared {S : Finset P} {x d y : P} (hx : InSED3 S x) (hd : InSED3 S d)
    (hy : y ∈ segment ℝ x d) (hyx : y ≠ x) (hyd : y ≠ d) : InInt3 S y := by
  have hxd : x ≠ d := by
    rintro rfl
    rw [segment_same, Set.mem_singleton_iff] at hy
    exact hyx hy
  have hpos : radius S / 3 ≠ 0 := by
    intro h0
    unfold InSED3 at hx hd
    rw [h0] at hx hd
    exact hxd ((dist_le_zero.1 hx).trans (dist_le_zero.1 hd).symm)
  have hop := mem_openSegment_of_ne_left_right hyx.symm hyd.symm hy
  have := (strictConvex_closedBall ℝ (center S) (radius S / 3)).openSegment_subset
    (Metric.mem_closedBall.2 hx) (Metric.mem_closedBall.2 hd) hxd hop
  rw [interior_closedBall _ hpos, Metric.mem_ball] at this
  exact this

end

end MobilityMatters.Survey.UniformCircleFormation.Shared
