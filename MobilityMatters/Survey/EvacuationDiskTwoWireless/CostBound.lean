module

public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Plan
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact optimization of the opposite-boundary wireless evacuation cost.

The upper bound is proved from sine concavity on `[0, π]`, using the
supporting tangent at `2 * π / 3`; no optimization hypothesis is assumed.
-/

namespace MobilityMatters.Survey.EvacuationDisk.TwoWireless

/-- The maximizing angle belongs to the allowed interval. -/
theorem two_pi_div_three_mem :
    2 * Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := by
  constructor <;> linarith [Real.pi_pos]

/-- Exact sine value, obtained by reflection from `π / 3`. -/
theorem sin_two_pi_div_three :
    Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

/-- Exact cosine value, obtained by reflection from `π / 3`. -/
theorem cos_two_pi_div_three :
    Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

/-- Sine lies below its tangent at `2π/3` throughout `[0, π]`.
The two secant inequalities include the endpoints of the interval. -/
theorem sin_le_tangent_two_pi_div_three {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    Real.sin θ ≤ Real.sqrt 3 / 2 - (1 / 2 : ℝ) * (θ - 2 * Real.pi / 3) := by
  have hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hθ0, hθpi⟩
  have hd : HasDerivAt Real.sin (-(1 / 2 : ℝ)) (2 * Real.pi / 3) := by
    simpa only [cos_two_pi_div_three] using
      Real.hasDerivAt_sin (2 * Real.pi / 3)
  rcases lt_trichotomy θ (2 * Real.pi / 3) with hlt | heq | hgt
  · have hs := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt
      hθ two_pi_div_three_mem hlt hd
    rw [slope_def_field] at hs
    have hm := (le_div_iff₀ (sub_pos.mpr hlt)).mp hs
    rw [sin_two_pi_div_three] at hm
    linarith
  · simp only [heq, sin_two_pi_div_three, sub_self, mul_zero, sub_zero,
      le_refl]
  · have hs := strictConcaveOn_sin_Icc.concaveOn.slope_le_of_hasDerivAt
      two_pi_div_three_mem hθ hgt hd
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hgt)).mp hs
    rw [sin_two_pi_div_three] at hm
    linarith

/-- The exact real-analysis cost bound for every angle in `[0, π]`. -/
theorem angle_cost_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    θ + 2 * Real.sin θ ≤ 2 * Real.pi / 3 + Real.sqrt 3 := by
  linarith [sin_le_tangent_two_pi_div_three hθ0 hθpi]

/-- The upper bound is attained at `2π/3`. -/
theorem angle_cost_at_max :
    2 * Real.pi / 3 + 2 * Real.sin (2 * Real.pi / 3) =
      2 * Real.pi / 3 + Real.sqrt 3 := by
  rw [sin_two_pi_div_three]
  ring

/-- Thus `2π/3 + √3` really is the maximum, not merely an upper bound. -/
theorem angle_cost_isGreatest :
    IsGreatest
      ((fun θ : ℝ => θ + 2 * Real.sin θ) '' Set.Icc (0 : ℝ) Real.pi)
      (2 * Real.pi / 3 + Real.sqrt 3) := by
  constructor
  · exact ⟨2 * Real.pi / 3, two_pi_div_three_mem, angle_cost_at_max⟩
  · rintro y ⟨θ, hθ, rfl⟩
    exact angle_cost_le hθ.1 hθ.2

/-- Including the initial unit radial motion gives the bound from `Plan`. -/
theorem one_add_angle_cost_le_bound {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    1 + θ + 2 * Real.sin θ ≤ bound := by
  unfold bound
  linarith [angle_cost_le hθ0 hθpi]

/-- The full bound is attained at the same angle. -/
theorem one_add_angle_cost_at_max :
    1 + 2 * Real.pi / 3 + 2 * Real.sin (2 * Real.pi / 3) = bound := by
  unfold bound
  rw [sin_two_pi_div_three]
  ring

theorem bound_ge_one : 1 ≤ bound := by
  unfold bound
  linarith [Real.pi_pos, Real.sqrt_nonneg (3 : ℝ)]

theorem bound_pos : 0 < bound := by
  linarith [bound_ge_one]

end MobilityMatters.Survey.EvacuationDisk.TwoWireless
