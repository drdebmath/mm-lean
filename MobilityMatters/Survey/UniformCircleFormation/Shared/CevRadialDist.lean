module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
# Shared radial distance lemma

| Source | Lean name | Status |
| --- | --- | --- |
| helper (radial geometry) | `radial_dist_shared` | PROVED |

The point at distance `ρ` from `c` on the ray from `c` through `x` is at distance `ρ` from `c`.
Replaces the copies `cev_radial_dist`, `pc_radial_dist` and `icv_radial_dist`
(cleanup task #5033); those names remain as thin applications.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Shared

/-- Scaling `x - c` by `ρ / dist x c` and adding `c` gives a point at distance `ρ` from `c`. -/
theorem radial_dist_shared {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c x : E} {ρ : ℝ} (hd : 0 < dist x c) (hρ : 0 ≤ ρ) :
    dist (c + (ρ / dist x c) • (x - c)) c = ρ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hρ hd.le), ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']

end MobilityMatters.Survey.UniformCircleFormation.Shared
