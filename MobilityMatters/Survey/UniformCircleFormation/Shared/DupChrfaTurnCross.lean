module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04

@[expose] public section

/-!
# ASYNC uniform circle formation: shared sixty-degree turn helper (cleanup #6647)

One proof of the helper that `AsyncCircleLookCentralHalfRaysFreshA` and
`AsyncCircleLookCentralHalfSafeATurn` each proved privately. No survey row is touched.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) a sixty-degree turn leaves the line of `u` | `dup_chrfa_turn_cross` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- If the angle between `u ≠ 0` and `w` is `π / 3`, then `cross u w ≠ 0`. -/
theorem dup_chrfa_turn_cross {u w : P} (hu : u ≠ 0)
    (hθ : InnerProductGeometry.angle u w = Real.pi / 3) :
    cross u w ≠ 0 := by
  intro hz
  obtain ⟨t, ht⟩ := ch4_parallel hu hz
  have hdot := ch4_turn_inner hθ
  rw [ht, real_inner_smul_right, real_inner_self_eq_norm_sq] at hdot
  have htp : 0 < t := by
    by_contra! hle
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _))) hdot
  have hcos := InnerProductGeometry.cos_angle u w
  rw [hθ, Real.cos_pi_div_three, ht, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, abs_of_pos htp] at hcos
  have hden : ‖u‖ * (t * ‖u‖) = t * ‖u‖ ^ 2 := by ring
  rw [hden, div_self hdot.ne'] at hcos
  norm_num at hcos

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
