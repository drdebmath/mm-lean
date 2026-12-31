module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Shared helper: the squared distance of two points of the plane in coordinates (hub task 4983)

`dist_sq_coordinates` is the proof common to the three former copies
`AsyncDisorientedRule.Three.dist_sq_coordinates` (`AsyncDisorientedThreeGeom.lean`) and
`AsyncDisorientedRule.Three.dsq` (`AsyncDisorientedThreeTypeI.lean`,
`AsyncDisorientedThreeTypeII.lean`); each keeps its old name as a thin application. A point of
the plane `P = EuclideanSpace ℝ (Fin 2)` (`Plane/Robots.lean`) has the two coordinates
`x.ofLp 0`, `x.ofLp 1`, and the Euclidean distance is Pythagoras in them.

| source | Lean name | status |
|---|---|---|
| squared distance of two points of the plane in coordinates | `dist_sq_coordinates` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.Shared

open MobilityMatters.Plane

/-- **Pythagoras in coordinates**: `|xy|² = (x₀ − y₀)² + (x₁ − y₁)²` for two points of the
plane. -/
theorem dist_sq_coordinates (x y : P) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp only [Real.dist_eq, sq_abs]

end MobilityMatters.Survey.PatternFormation.Shared
