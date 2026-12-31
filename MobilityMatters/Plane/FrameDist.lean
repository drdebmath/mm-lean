module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# A frame scales every distance by its unit (hub tasks 4935, 6417)

`frame_dist_toLocal` is the proof common to the three former copies
`AsyncDisorientedRule.dist_toLocal_cr` (`AsyncDisorientedGlobalRule.lean`),
`AsyncDisorientedRule.Three.toLocal_dist` (`AsyncDisorientedThreeGeom.lean`) and
`ChiralityRule.dist_toLocal_cr` (`ChiralityGlobalRule.lean`); each keeps its old name as a thin
application. A robot's frame (`Frame`, `Plane/Robots.lean`) reads the plane by
`x ↦ scale • R (x - origin)` with `R` orthogonal, so it multiplies every distance by `scale`
(the frames of [Cicerone2019Asynchronous] §1.2 and [Cicerone2021Solving] §II are similarities).

Moved here from `Survey/PatternFormation/Shared/DistTolocalCr.lean`, so that other families can use
it without importing pattern formation; the declaration keeps its full name and namespace.

| source | Lean name | status |
|---|---|---|
| a frame scales every distance by its unit | `frame_dist_toLocal` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.Shared

open MobilityMatters.Plane

/-- **A frame scales every distance by its unit**: `|F x − F y| = scale · |x − y|`, from the
orthogonality of the frame's matrix. -/
theorem frame_dist_toLocal (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y := by
  have h00 := congrFun (congrFun F.orthogonal 0) 0
  have h01 := congrFun (congrFun F.orthogonal 0) 1
  have h11 := congrFun (congrFun F.orthogonal 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one] at h00 h01 h11
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    ← Real.sqrt_sq F.scale_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Frame.toLocal, Real.dist_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq_abs]
  linear_combination (F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2) * h00 +
    (2 * F.scale ^ 2 * (x.ofLp 0 - y.ofLp 0) * (x.ofLp 1 - y.ofLp 1)) * h01 +
    (F.scale ^ 2 * (x.ofLp 1 - y.ofLp 1) ^ 2) * h11

end MobilityMatters.Survey.PatternFormation.Shared
