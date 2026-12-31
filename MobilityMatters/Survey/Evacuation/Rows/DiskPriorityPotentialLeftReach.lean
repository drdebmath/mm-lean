module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The greedy step before the log-convexity threshold ends before `12/5`

Subtask of hub task 551 (`pot_step_before`, `DiskPriorityPotentialLeft.lean`). For
`h = 2(2-√2)π/n`, `R = 1 + 4(√2-1)π/n - h`, `K = (R²-1)/2`, `n ≥ 4`, `y ∈ [0, π]` and
`q(cos y) ≤ 0` (that is `y ≤ ψ*`), the step `z = y + h + K/(R - cos y)` ends at most at `12/5`.
Numerically the maximum is `z ≈ 2.333` at `n = 4`, `y = ψ* ≈ 0.578`.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- Quartic lower bound `x²/2 - x⁴/24 ≤ 1 - cos x` on `[0, 4]`. -/
theorem reach_one_sub_cos_ge (x : ℝ) (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
  have hs := Real.sin_ge_sub_cube (x := x / 2) (by linarith)
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h2 : Real.cos x = Real.cos (2 * (x / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hp : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    have : (x / 2) ^ 2 ≤ 4 := by nlinarith
    have : (x / 2) ^ 3 / 6 ≤ x / 2 := by nlinarith
    linarith
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
    exact pow_le_pow_left₀ hp hs 2
  rw [hc]
  nlinarith [pow_nonneg h0 6]

/-- Polynomial core for `n ≥ 6`. -/
theorem reach_poly_ge6 (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 0.7405) :
    0.34316 * w * (1 + w) < ((7/5 - w)^2/2 - (7/5 - w)^4/24) * (1 + 2*w) := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]

/-- Polynomial core for `n = 4`. -/
theorem reach_poly_4 (y : ℝ) (h0 : 0.289 ≤ y) (h1 : y ≤ 0.661) :
    0 ≤ 0.38116 * (0.289275 - y) + (1.47983 - y) * (y^2/2 - y^4/24) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h0)]

/-- Polynomial core for `n = 5`. -/
theorem reach_poly_5 (y : ℝ) (h0 : 0.5114 ≤ y) (h1 : y ≤ 0.62) :
    0 ≤ 0.30493 * (0.51142 - y) + (1.66386 - y) * (y^2/2 - y^4/24) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h0)]

/-- The algebraic core in the variables `w = √2 π / n`, `d = R - 1`, `u = 1 - cos y`. -/
theorem reach_core (s w d h y u : ℝ) (hs : 1.41421 < s) (hs' : s < 1.41422) (hw0 : 0 < w)
    (hd : d = (6 - 4 * s) * w) (hh : h = (2 * s - 2) * w) (hu0 : 0 ≤ u)
    (hU : u * (1 + d / 2) * (1 + 2 * w) ≤ d * (1 + w)) (hy0 : 0 ≤ y)
    (hlow : y ^ 2 / 2 - y ^ 4 / 24 ≤ u)
    (hmono : ∀ t, 0 ≤ t → t ≤ 4 → t < y → t ^ 2 / 2 - t ^ 4 / 24 < u)
    (hcase : w ≤ 0.7405 ∨ (1.110685 ≤ w ∧ w ≤ 1.110723) ∨ (0.888548 ≤ w ∧ w ≤ 0.888579)) :
    0 ≤ d * (7 / 5 - w - y) + (12 / 5 - h - y) * u := by
  have k1 := mul_le_mul_of_nonneg_right hs.le hw0.le
  have k2 := mul_le_mul_of_nonneg_right hs'.le hw0.le
  have hdlo : (0.34312 : ℝ) * w ≤ d := by rw [hd]; linarith
  have hdhi : d ≤ 0.34316 * w := by rw [hd]; linarith
  have hhhi : h ≤ 0.82844 * w := by rw [hh]; linarith
  have hdpos : 0 < d := by linarith
  have hhd : h + d / 2 = w := by rw [hh, hd]; ring
  by_cases hyt : y ≤ 7 / 5 - w
  · have h1 : 0 ≤ 12 / 5 - h - y := by linarith
    have := mul_nonneg h1 hu0
    have := mul_nonneg hdpos.le (sub_nonneg.2 hyt)
    linarith
  push Not at hyt
  have hpos1 : 0 < 1 + 2 * w := by linarith
  rcases hcase with hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · exfalso
    have ht := hmono (7 / 5 - w) (by linarith) (by linarith) hyt
    have hp := reach_poly_ge6 w hw0.le hc
    have hA : u * (1 + 2 * w) ≤ u * (1 + d / 2) * (1 + 2 * w) := by
      have : 0 ≤ u * (1 + 2 * w) * (d / 2) := by positivity
      linarith [show u * (1 + d / 2) * (1 + 2 * w) = u * (1 + 2 * w) + u * (1 + 2 * w) * (d / 2)
        by ring]
    have hB : ((7/5 - w)^2/2 - (7/5 - w)^4/24) * (1 + 2*w) < u * (1 + 2 * w) :=
      mul_lt_mul_of_pos_right ht hpos1
    have hC : d * (1 + w) ≤ 0.34316 * w * (1 + w) :=
      mul_le_mul_of_nonneg_right hdhi (by linarith)
    linarith
  · -- n = 4
    have hdh : d ≤ 0.38116 := by linarith
    have hyY : y ≤ 0.661 := by
      by_contra hY
      push Not at hY
      have ht := hmono 0.661 (by norm_num) (by norm_num) hY
      have hu' : (0.2105 : ℝ) < u := by norm_num at ht ⊢; linarith
      have hdl : (0.38109 : ℝ) ≤ d := by linarith
      have h3 : (1 + 0.38109 / 2 : ℝ) ≤ 1 + d / 2 := by linarith
      have h4 : (1 + 2 * 1.110685 : ℝ) ≤ 1 + 2 * w := by linarith
      have e0 := mul_le_mul h3 h4 (by norm_num) (by linarith)
      have e1 : (0.2105 : ℝ) * ((1 + d / 2) * (1 + 2 * w)) < u * ((1 + d / 2) * (1 + 2 * w)) :=
        mul_lt_mul_of_pos_right hu' (by positivity)
      have e3 : d * (1 + w) ≤ 0.381156 * (1 + 1.110723) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have : u * (1 + d / 2) * (1 + 2 * w) = u * ((1 + d / 2) * (1 + 2 * w)) := by ring
      norm_num at e0 e3
      linarith
    have hp := reach_poly_4 y (by linarith) hyY
    have hB : (1.47983 : ℝ) ≤ 12 / 5 - h := by linarith
    have hlow' : 0 ≤ u - (y ^ 2 / 2 - y ^ 4 / 24) := by linarith
    have hyB : 0 ≤ 12 / 5 - h - y := by linarith
    have hphi : 0 ≤ y ^ 2 / 2 - y ^ 4 / 24 := by
      have hy2 : y ^ 2 ≤ 1 := by
        have := mul_le_mul hyY hyY hy0 (by norm_num)
        nlinarith
      have : y ^ 2 / 2 - y ^ 4 / 24 = y ^ 2 * (1 / 2 - y ^ 2 / 24) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg y) (by linarith)
    have k3 := mul_nonneg (sub_nonneg.2 hdh) (sub_nonneg.2 hyt.le)
    have k4 := mul_nonneg hyB hlow'
    have k5 := mul_nonneg (sub_nonneg.2 hB) hphi
    linarith
  · -- n = 5
    have hdh : d ≤ 0.30493 := by linarith
    have hyY : y ≤ 0.62 := by
      by_contra hY
      push Not at hY
      have ht := hmono 0.62 (by norm_num) (by norm_num) hY
      have hu' : (0.186 : ℝ) < u := by norm_num at ht ⊢; linarith
      have hdl : (0.30487 : ℝ) ≤ d := by linarith
      have h3 : (1 + 0.30487 / 2 : ℝ) ≤ 1 + d / 2 := by linarith
      have h4 : (1 + 2 * 0.888548 : ℝ) ≤ 1 + 2 * w := by linarith
      have e0 := mul_le_mul h3 h4 (by norm_num) (by linarith)
      have e1 : (0.186 : ℝ) * ((1 + d / 2) * (1 + 2 * w)) < u * ((1 + d / 2) * (1 + 2 * w)) :=
        mul_lt_mul_of_pos_right hu' (by positivity)
      have e3 : d * (1 + w) ≤ 0.304925 * (1 + 0.888579) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have : u * (1 + d / 2) * (1 + 2 * w) = u * ((1 + d / 2) * (1 + 2 * w)) := by ring
      norm_num at e0 e3
      linarith
    have hp := reach_poly_5 y (by linarith) hyY
    have hB : (1.66386 : ℝ) ≤ 12 / 5 - h := by linarith
    have hlow' : 0 ≤ u - (y ^ 2 / 2 - y ^ 4 / 24) := by linarith
    have hyB : 0 ≤ 12 / 5 - h - y := by linarith
    have hphi : 0 ≤ y ^ 2 / 2 - y ^ 4 / 24 := by
      have hy2 : y ^ 2 ≤ 1 := by
        have := mul_le_mul hyY hyY hy0 (by norm_num)
        nlinarith
      have : y ^ 2 / 2 - y ^ 4 / 24 = y ^ 2 * (1 / 2 - y ^ 2 / 24) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg y) (by linarith)
    have k3 := mul_nonneg (sub_nonneg.2 hdh) (sub_nonneg.2 hyt.le)
    have k4 := mul_nonneg hyB hlow'
    have k5 := mul_nonneg (sub_nonneg.2 hB) hphi
    linarith

/-- **The step ends before `12/5`** on the arc `q(cos y) ≤ 0`. -/
theorem pot_step_before_reach (n : ℕ) (hn : 4 ≤ n) (h R K y : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    y + (h + K / (R - Real.cos y)) ≤ 12 / 5 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hslo : (1.414213 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hshi : Real.sqrt 2 < 1.414214 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpilo := Real.pi_gt_d6
  have hpihi := Real.pi_lt_d6
  have hpi4 : Real.pi ≤ 4 := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.sqrt 2 * Real.pi / n := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  obtain ⟨d, hdR⟩ : ∃ d : ℝ, R = 1 + d := ⟨R - 1, by ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, Real.cos y = 1 - u := ⟨1 - Real.cos y, by ring⟩
  have hd : d = (6 - 4 * Real.sqrt 2) * w := by
    have : d = R - 1 := by rw [hdR]; ring
    rw [this, hR, hh, hw]
    linear_combination (4 * Real.pi / n) * hs2
  have hh' : h = (2 * Real.sqrt 2 - 2) * w := by
    rw [hh, hw]
    linear_combination (-2 * Real.pi / n) * hs2
  have hhd : w = h + d / 2 := by rw [hd, hh']; ring
  have hu0 : 0 ≤ u := by linarith [Real.cos_le_one y]
  have hu2 : u ≤ 2 := by linarith [Real.neg_one_le_cos y]
  have hdpos : 0 < d := by
    rw [hd]; apply mul_pos _ hw0; linarith
  have hhpos : 0 < h := by
    rw [hh']; apply mul_pos _ hw0; linarith
  -- the cubic in `u = 1 - cos y`
  have key : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
      (2 * (h * R + K) - K) =
      -(d * (d * (1 + w))) + u * (d * (1 + d / 2)) * (1 + 2 * w) + h * u ^ 2 * (3 - u) := by
    rw [hK, hu, hdR, hhd]; ring
  have hq' : u * (1 + d / 2) * (1 + 2 * w) * d ≤ d * (1 + w) * d := by
    have : 0 ≤ h * u ^ 2 * (3 - u) := by
      apply mul_nonneg (mul_nonneg hhpos.le (sq_nonneg u)); linarith
    rw [key] at hq
    linarith
  have hU : u * (1 + d / 2) * (1 + 2 * w) ≤ d * (1 + w) := by
    have := le_of_mul_le_mul_right hq' hdpos
    linarith
  have hlow : y ^ 2 / 2 - y ^ 4 / 24 ≤ u := by
    have := reach_one_sub_cos_ge y hy0 (by linarith); linarith
  have hmono : ∀ t, 0 ≤ t → t ≤ 4 → t < y → t ^ 2 / 2 - t ^ 4 / 24 < u := by
    intro t ht0 ht4 hty
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi ht0 hyπ hty
    have h2 := reach_one_sub_cos_ge t ht0 ht4
    linarith
  have hsp_lo : (1.414213 * 3.141592 : ℝ) ≤ Real.sqrt 2 * Real.pi :=
    mul_le_mul hslo.le hpilo.le (by norm_num) (by positivity)
  have hsp_hi : Real.sqrt 2 * Real.pi ≤ 1.414214 * 3.141593 :=
    mul_le_mul hshi.le hpihi.le (by positivity) (by norm_num)
  have hcase : w ≤ 0.7405 ∨ (1.110685 ≤ w ∧ w ≤ 1.110723) ∨
      (0.888548 ≤ w ∧ w ≤ 0.888579) := by
    rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with h4 | h5 | h6
    · subst h4
      right; left
      rw [hw]; push_cast
      constructor <;> norm_num at hsp_lo hsp_hi ⊢ <;> linarith
    · subst h5
      right; right
      rw [hw]; push_cast
      constructor <;> norm_num at hsp_lo hsp_hi ⊢ <;> linarith
    · left
      have h6' : (6 : ℝ) ≤ n := by exact_mod_cast h6
      have : w ≤ Real.sqrt 2 * Real.pi / 6 := by
        rw [hw]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h6'
      norm_num at hsp_hi
      linarith
  have core := reach_core (Real.sqrt 2) w d h y u (by linarith) (by linarith) hw0 hd hh' hu0 hU
    hy0 hlow hmono hcase
  have hden : R - Real.cos y = d + u := by rw [hdR, hu]; ring
  rw [hden]
  have hpos : 0 < d + u := by linarith
  have hKd : K = d * (1 + d / 2) := by rw [hK, hdR]; ring
  have : K / (d + u) ≤ 12 / 5 - h - y := by
    rw [div_le_iff₀ hpos, hKd]
    nlinarith
  linarith

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
