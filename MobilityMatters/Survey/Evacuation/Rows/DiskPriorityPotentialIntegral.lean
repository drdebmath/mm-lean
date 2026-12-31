module

public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Priority evacuation of the disk: closed form of the first-order servant count (stub)

Hub task 532 (subtask). With `P = hR + K`, `1/potA = 1/h - (K/h)/(P - h cos t)` and
`∫₀^ψ dt/(P - h cos t) = 2/√(P² - h²) · arctan(√((P + h)/(P - h)) · tan(ψ/2))` on `[0, π)`.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- Derivative of `arctan (τ tan (t/2))` where `cos (t/2) ≠ 0`. -/
theorem hasDerivAt_arctan_tau_tan_half (τ t : ℝ) (hc : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (fun x => Real.arctan (τ * Real.tan (x / 2)))
      (τ / (2 * (Real.cos (t / 2) ^ 2 + τ ^ 2 * Real.sin (t / 2) ^ 2))) t := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have h2 : HasDerivAt (fun x => Real.tan (x / 2)) (1 / Real.cos (t / 2) ^ 2 * (1 / 2)) t := by
    have := (Real.hasDerivAt_tan hc).comp t h1
    exact this
  have h3 := (h2.const_mul τ).arctan
  convert h3 using 1
  rw [Real.tan_eq_sin_div_cos]
  have hc2 : Real.cos (t / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hpos : 0 < Real.cos (t / 2) ^ 2 + τ ^ 2 * Real.sin (t / 2) ^ 2 := by positivity
  field_simp

/-- **Closed form of `∫₀^ψ 1/potA`** for `0 < h`, `0 < K`, `1 < R` and `0 ≤ ψ < π`. -/
theorem integral_inv_potA (h R K ψ : ℝ) (hh : 0 < h) (hK : 0 < K) (hR : 1 < R)
    (hψ0 : 0 ≤ ψ) (hψπ : ψ < Real.pi) :
    (∫ t in (0 : ℝ)..ψ, 1 / potA h R K t) =
      ψ / h - 2 * K / (h * Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) *
        Real.arctan (Real.sqrt ((h * R + K + h) / (h * R + K - h)) * Real.tan (ψ / 2)) := by
  set P := h * R + K with hP
  set s := Real.sqrt (P ^ 2 - h ^ 2) with hs
  set τ := Real.sqrt ((P + h) / (P - h)) with hτ
  have hPh : 0 < P - h := by
    have : h < h * R := by nlinarith
    linarith
  have hPh' : 0 < P + h := by linarith
  have hs2 : s ^ 2 = P ^ 2 - h ^ 2 := Real.sq_sqrt (by nlinarith)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hτ2 : τ ^ 2 = (P + h) / (P - h) := Real.sq_sqrt (by positivity)
  have hτpos : 0 ≤ τ := Real.sqrt_nonneg _
  have hτs : τ * (P - h) = s := by
    have hsq : (τ * (P - h)) ^ 2 = s ^ 2 := by
      rw [mul_pow, hτ2, hs2]; field_simp; ring
    exact (pow_left_inj₀ (by positivity) hspos.le two_ne_zero).mp hsq
  have hRc : ∀ t : ℝ, 0 < R - Real.cos t := fun t => by
    have := Real.cos_le_one t; linarith
  have hden : ∀ t : ℝ, 0 < P - h * Real.cos t := fun t => by
    have := Real.cos_le_one t; nlinarith
  -- the antiderivative
  let F : ℝ → ℝ := fun x => x / h - 2 * K / (h * s) * Real.arctan (τ * Real.tan (x / 2))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) ψ, HasDerivAt F (1 / potA h R K x) x := by
    intro x hx
    rw [Set.uIcc_of_le hψ0] at hx
    have hx2 : Real.cos (x / 2) ≠ 0 := by
      apply ne_of_gt
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [hx.1, hx.2, Real.pi_pos]
    have hG := hasDerivAt_arctan_tau_tan_half τ x hx2
    have hF := ((hasDerivAt_id x).div_const h).sub (hG.const_mul (2 * K / (h * s)))
    convert hF using 1
    · funext y; simp [F]
    have hcx : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    have hsx : Real.sin (x / 2) ^ 2 = 1 - Real.cos (x / 2) ^ 2 := Real.sin_sq _
    have hq : Real.cos (x / 2) ^ 2 + τ ^ 2 * Real.sin (x / 2) ^ 2 =
        (P - h * Real.cos x) / (P - h) := by
      rw [hτ2, hsx, hcx]; field_simp; ring
    have hq2 : τ / (2 * (Real.cos (x / 2) ^ 2 + τ ^ 2 * Real.sin (x / 2) ^ 2)) =
        s / (2 * (P - h * Real.cos x)) := by
      rw [hq, ← hτs]; have := hden x; field_simp
    rw [hq2]
    have hd := hden x
    have hr := hRc x
    unfold potA
    rw [hP] at hd ⊢
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => 1 / potA h R K t) MeasureTheory.volume 0 ψ := by
    apply ContinuousOn.intervalIntegrable
    apply Continuous.continuousOn
    unfold potA
    have hcont : Continuous fun t => h + K / (R - Real.cos t) :=
      continuous_const.add (continuous_const.div (continuous_const.sub Real.continuous_cos)
        (fun t => (hRc t).ne'))
    exact continuous_const.div hcont (fun t => by
      have := hRc t; have : 0 < K / (R - Real.cos t) := div_pos hK this; linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
