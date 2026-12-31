module

public import MobilityMatters.Specs.Plane

@[expose] public section

/-!
# The vertices of a regular polygon are on its circle (hub task #6419)

| Source | Lean name | Status |
|---|---|---|
| elementary fact, no paper | `dist_ngonVertex_centre` | PROVED |

The family `circle-formation` has the same fact as `CircleFormation.dist_ngonVertex`
(`Survey/CircleFormation/Goal.lean`).  It is proved here again under a new name, by the brief of
hub task #6419, so that the rows of uniform circle formation import no other family.
-/

namespace MobilityMatters.Survey.UniformCircleFormation

open MobilityMatters.Plane
open MobilityMatters.Specs

/-- Every vertex of the regular `n`-gon with centre `o` and radius `r > 0` is at distance `r`
from `o`. -/
theorem dist_ngonVertex_centre {n : ℕ} (o : P) {r θ : ℝ} (hr : 0 < r) (i : Fin n) :
    dist (ngonVertex o r θ i) o = r := by
  refine (sq_eq_sq₀ dist_nonneg hr.le).mp ?_
  rw [dist_eq_norm, ngonVertex, add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  have hcs := Real.cos_sq_add_sin_sq (θ + 2 * Real.pi * i / n)
  norm_num
  nlinarith [hcs]

end MobilityMatters.Survey.UniformCircleFormation
