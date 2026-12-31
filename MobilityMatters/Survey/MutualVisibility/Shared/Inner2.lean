module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Shared plane fact: the inner product in coordinates

Status: PROVED. One reusable lemma replacing five identical copies in the `LightsSsyncNonrigid/Hull`
files (`CornerPersist.inner2`, `CornerWedge.inner_coord`, `MoverInside.inner2`, `Normals.inner_two`,
`RoundInjective.inner_coord`). New helper, no paper attribution, no survey claim.

| source | Lean name | status |
|---|---|---|
| `⟪x, y⟫ = x₀ y₀ + x₁ y₁` on the plane `P` | `inner_coord2` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.Inner2

open MobilityMatters.Plane

/-- The Euclidean inner product on the plane in coordinates: `⟪x, y⟫ = x 0 * y 0 + x 1 * y 1`. -/
theorem inner_coord2 (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

end MobilityMatters.Survey.MutualVisibility.Shared.Inner2
