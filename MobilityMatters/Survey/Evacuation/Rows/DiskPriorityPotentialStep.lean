module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# One greedy step of a positive log-convex allowance

If `A` is positive and continuous on `[y, y + A y]` and `log ∘ A` is convex there, the step
`y ↦ y + A y` raises `∫ dt/A + (log A)/2` by at least `1`.

Proof. Set `δ = A y` and `w(u) = log(A(y + δ u)/A y)` on `[0, 1]`. Convexity gives
`w(u) ≤ u w(1)`. Hence `∫₀¹ exp(-w) ≥ ∫₀¹ exp(-u w(1))`, and the change of variables
`t = y + δ u` turns the left side into `∫_y^{y+δ} dt/A`. The elementary function
`(1 - exp(-c))/c + c/2` (value `1` at `c = 0`) is at least `1` for every real `c`,
by `exp t ≥ 1 + t + t²/2`. (The Lean proof uses the shorter route
`exp(-c u) ≥ 1 - c u`, whose integral over `[0, 1]` is `1 - c/2`.)

| Source | Lean name | Status |
|---|---|---|
| step of the servant-count potential (device for [Czyzowicz2018Priority] Thm 1, pp.5-13) | `potIncrement_of_logConvex` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- Pointwise lower bound: `1/A t ≥ (1 - c (t-y)/δ)/δ` with `c = log(A(y+δ)/A y)`. -/
theorem potIncrement_inv_ge_linear (A : ℝ → ℝ) (y : ℝ)
    (hApos : ∀ t, y ≤ t → t ≤ y + A y → 0 < A t)
    (hconv : ConvexOn ℝ (Set.Icc y (y + A y)) (fun t => Real.log (A t)))
    (hAy : 0 < A y) (t : ℝ) (ht1 : y ≤ t) (ht2 : t ≤ y + A y) :
    (1 - Real.log (A (y + A y) / A y) * ((t - y) / A y)) / A y ≤ (1 : ℝ) / A t := by
  set δ := A y with hδ
  set c := Real.log (A (y + δ) / δ) with hc
  set s := (t - y) / δ with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hAy.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hAy]; linarith
  have hAt : 0 < A t := hApos t ht1 ht2
  have hAe : 0 < A (y + δ) := hApos _ (by linarith) le_rfl
  have hmem1 : y ∈ Set.Icc y (y + δ) := ⟨le_rfl, by linarith⟩
  have hmem2 : y + δ ∈ Set.Icc y (y + δ) := ⟨by linarith, le_rfl⟩
  have key := hconv.2 hmem1 hmem2 (sub_nonneg.mpr hs1) hs0 (by ring)
  have hpt : (1 - s) • y + s • (y + δ) = t := by
    simp only [smul_eq_mul]; rw [hs]; field_simp; ring
  rw [hpt] at key
  simp only [smul_eq_mul] at key
  -- log A t ≤ log δ + s c
  have hlog : Real.log (A t) ≤ Real.log δ + s * c := by
    rw [hc, Real.log_div hAe.ne' hAy.ne']; nlinarith
  have hAt_le : A t ≤ δ * Real.exp (s * c) := by
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hAt, Real.exp_add, Real.exp_log hAy] at this
  have h1 : Real.exp (-(s * c)) / δ ≤ 1 / A t := by
    rw [div_le_div_iff₀ hAy hAt, one_mul]
    calc Real.exp (-(s * c)) * A t ≤ Real.exp (-(s * c)) * (δ * Real.exp (s * c)) :=
          mul_le_mul_of_nonneg_left hAt_le (Real.exp_pos _).le
      _ = δ := by rw [mul_left_comm, ← Real.exp_add]; simp
  have h2 : 1 - c * s ≤ Real.exp (-(s * c)) := by
    have := Real.add_one_le_exp (-(s * c)); linarith
  calc (1 - c * s) / δ ≤ Real.exp (-(s * c)) / δ := div_le_div_of_nonneg_right h2 hAy.le
    _ ≤ 1 / A t := h1

/-- **A log-convex positive allowance gains at least one over its own step.** -/
theorem potIncrement_of_logConvex (A : ℝ → ℝ) (y : ℝ)
    (hApos : ∀ t, y ≤ t → t ≤ y + A y → 0 < A t)
    (hAcont : ContinuousOn A (Set.Icc y (y + A y)))
    (hconv : ConvexOn ℝ (Set.Icc y (y + A y)) (fun t => Real.log (A t)))
    (hAy : 0 < A y) :
    1 ≤ (∫ t in y..(y + A y), (1 : ℝ) / A t) + Real.log (A (y + A y) / A y) / 2 := by
  set δ := A y with hδ
  set c := Real.log (A (y + δ) / δ) with hc
  have hle : y ≤ y + δ := by linarith
  have hcont : ContinuousOn (fun t => (1 : ℝ) / A t) (Set.uIcc y (y + δ)) := by
    rw [Set.uIcc_of_le hle]
    exact continuousOn_const.div hAcont (fun t ht => (hApos t ht.1 ht.2).ne')
  have hlin : (∫ t in y..(y + δ), (1 - c * ((t - y) / δ)) / δ) = 1 - c / 2 := by
    have hδ0 : δ ≠ 0 := hAy.ne'
    have hfun : (fun t : ℝ => (1 - c * ((t - y) / δ)) / δ)
        = fun t => (1 / δ + c * y / δ ^ 2) + (-(c / δ ^ 2)) * t := by
      funext t; field_simp; ring
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ => -(c / δ ^ 2) * t).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]; field_simp; ring
  have hmono : (∫ t in y..(y + δ), (1 - c * ((t - y) / δ)) / δ)
      ≤ ∫ t in y..(y + δ), (1 : ℝ) / A t := by
    apply intervalIntegral.integral_mono_on hle
    · exact (by fun_prop : Continuous fun t : ℝ => (1 - c * ((t - y) / δ)) / δ).intervalIntegrable _ _
    · exact hcont.intervalIntegrable
    · intro t ht
      exact potIncrement_inv_ge_linear A y hApos hconv hAy t ht.1 ht.2
  linarith

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
