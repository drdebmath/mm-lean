module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Log-convexity of `potA` on a greedy step, past the threshold

For `h = 2(2-√2)π/n`, `R = 1 + 4(√2-1)π/n - h`, `K = (R²-1)/2` and `n ≥ 4`,
`(log ∘ potA)''` has the sign of

`q(c) = h c³ - (R P + 2 h) c + (2 P - K)`, `P = h R + K`, `c = cos`.

(The `c²` terms cancel; `(log ∘ potA)'' = K q(cos) / (potA² (R - cos)⁴)`.)
`q` is strictly decreasing on `[-1, 1]` because `q'(c) = 3 h c² - (R P + 2 h) < 0`.
So `0 ≤ q(cos y)` with `y ∈ [0, π]` means `y ≥ ψ* = arccos(c*)`, `c*` the unique root in `(0, 1)`.
`log ∘ potA` is convex on `[ψ*, 2π - ψ*]`. The step stays inside: `A` decreases on `[0, π]`
(`A' = -K sin/(R-cos)² ≤ 0`), `A'` has a single minimum (`A''` changes sign once), so
`y ↦ y + A y` has its maximum on `[ψ*, π]` at an endpoint, and both endpoints are at most
`2π - ψ*` (`ψ* ≤ π/2`, `A(π) = √2 π/n`, `A(ψ*) ≤ A(0) = 1 + √2 π/n`).
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- Algebraic identity for the second derivative of `log ∘ potA`: with `s² + c² = 1`, the difference of the two quotient-rule terms equals `K · q(c) / ((h(R-c)+K)² (R-c)²)`, where `q(c) = h c³ - (R P + 2h) c + (2P - K)`, `P = hR + K`. The `s²` terms are rewritten as `1 - c²`, so the `c²` terms cancel. Used in `potA_logConvex_on_step` to read off the sign of the second derivative. -/
lemma potConvex_alg (h R K s c : ℝ) (hD : R - c ≠ 0) (hE : h * (R - c) + K ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) :
    (h * c * (h * (R - c) + K) - h * s * (h * s)) / (h * (R - c) + K) ^ 2 -
        (c * (R - c) - s * s) / (R - c) ^ 2 =
      K * (h * c ^ 3 - (R * (h * R + K) + 2 * h) * c + (2 * (h * R + K) - K)) /
        ((h * (R - c) + K) ^ 2 * (R - c) ^ 2) := by
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  rw [div_sub_div _ _ (pow_ne_zero 2 hE) (pow_ne_zero 2 hD)]
  congr 1
  have : s * s = 1 - c ^ 2 := by rw [← hs]; ring
  have e1 : h * s * (h * s) = h ^ 2 * (1 - c ^ 2) := by rw [← this]; ring
  rw [e1, this]; ring

/-- The cubic `q(c) = h c³ - (R P + 2h) c + (2P - K)`, `P = hR + K`, is antitone on `[-1, 1]` for `h > 0`, `R > 1`, `K > 0`: `a ≤ b` gives `q b ≤ q a`. Proof: `q a - q b = (b-a)((RP+2h) - h(a²+ab+b²))` with `a²+ab+b² ≤ 3` and `RP > h`. Used in `potA_logConvex_on_step` to transfer `q(cos y) ≥ 0` to `q(cos t) ≥ 0`. -/
lemma potConvex_q_anti (h R K a b : ℝ) (hh : 0 < h) (hR : 1 < R) (hK : 0 < K)
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    h * b ^ 3 - (R * (h * R + K) + 2 * h) * b + (2 * (h * R + K) - K) ≤
      h * a ^ 3 - (R * (h * R + K) + 2 * h) * a + (2 * (h * R + K) - K) := by
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have hR2 : 1 < R * R := by nlinarith
  have hRP : h < R * (h * R + K) := by nlinarith [mul_lt_mul_of_pos_left hR2 hh, mul_pos (by linarith : (0:ℝ) < R) hK]
  have key : h * a ^ 3 - (R * (h * R + K) + 2 * h) * a - (h * b ^ 3 - (R * (h * R + K) + 2 * h) * b)
      = (b - a) * ((R * (h * R + K) + 2 * h) - h * (a ^ 2 + a * b + b ^ 2)) := by ring
  have : 0 ≤ (b - a) * ((R * (h * R + K) + 2 * h) - h * (a ^ 2 + a * b + b ^ 2)) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

/-- First derivative of `f(t) = log (h + K / (R - cos t))`, namely `h sin t / (h(R - cos t) + K) - sin t / (R - cos t)`. Positivity of `R - cos t` and of the argument of `log` comes from `R > 1`, `h, K > 0`. Supplies the continuity and first-derivative hypotheses of `convexOn_of_hasDerivWithinAt2_nonneg` in `potA_logConvex_on_step`. -/
lemma potConvex_hasDeriv_f (h R K t : ℝ) (hh : 0 < h) (hR : 1 < R) (hK : 0 < K) :
    HasDerivAt (fun t => Real.log (h + K / (R - Real.cos t)))
      (h * Real.sin t / (h * (R - Real.cos t) + K) - Real.sin t / (R - Real.cos t)) t := by
  have hD : 0 < R - Real.cos t := by linarith [Real.cos_le_one t]
  have hE : 0 < h * (R - Real.cos t) + K := by positivity
  have hA : 0 < h + K / (R - Real.cos t) := by positivity
  have h1 : HasDerivAt (fun t => R - Real.cos t) (Real.sin t) t := by
    simpa using (Real.hasDerivAt_cos t).const_sub R
  have h2 := ((hasDerivAt_const t h).add ((hasDerivAt_const t K).div h1 hD.ne')).log hA.ne'
  simp only [Pi.add_apply, Pi.div_apply] at h2
  convert h2 using 1
  field_simp
  ring

/-- Derivative of the first derivative `f'` from `potConvex_hasDeriv_f`, in quotient-rule form (unsimplified). Its value is rewritten by `potConvex_alg` to the form `K q(cos t) / (…)`. Supplies the second-derivative hypothesis of `convexOn_of_hasDerivWithinAt2_nonneg` in `potA_logConvex_on_step`. -/
lemma potConvex_hasDeriv_f' (h R K t : ℝ) (hh : 0 < h) (hR : 1 < R) (hK : 0 < K) :
    HasDerivAt (fun t => h * Real.sin t / (h * (R - Real.cos t) + K) - Real.sin t / (R - Real.cos t))
      ((h * Real.cos t * (h * (R - Real.cos t) + K) - h * Real.sin t * (h * Real.sin t)) /
          (h * (R - Real.cos t) + K) ^ 2 -
        (Real.cos t * (R - Real.cos t) - Real.sin t * Real.sin t) / (R - Real.cos t) ^ 2) t := by
  have hD : 0 < R - Real.cos t := by linarith [Real.cos_le_one t]
  have hE : 0 < h * (R - Real.cos t) + K := by positivity
  have h1 : HasDerivAt (fun t => R - Real.cos t) (Real.sin t) t := by
    simpa using (Real.hasDerivAt_cos t).const_sub R
  have h3 : HasDerivAt (fun t => h * (R - Real.cos t) + K) (h * Real.sin t) t :=
    (h1.const_mul h).add_const K
  have h4 := (((Real.hasDerivAt_sin t).const_mul h).div h3 hE.ne').sub
    ((Real.hasDerivAt_sin t).div h1 hD.ne')
  exact h4


/-- Numerical facts about the parameters `h = 2(2-√2)π/n`, `R = 1 + 4(√2-1)π/n - h`, `K = (R²-1)/2` for `n ≥ 4`: `0 < h`, `1 < R`, `0 < K`, `h + K/(R-1) ≤ π` and `h + K ≤ π/2`. Proved from `√2 ∈ (1.414, 1.4143)`, `π ≤ 4` and `x = π/n ≤ π/4`. The last two bounds are the step-length hypotheses used by `potConvex_cos_contain`. -/
lemma potConvex_params (n : ℕ) (hn : 4 ≤ n) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    0 < h ∧ 1 < R ∧ 0 < K ∧ h + K / (R - 1) ≤ Real.pi ∧ h + K ≤ Real.pi / 2 := by
  set x := Real.pi / (n : ℝ) with hxdef
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < x := div_pos Real.pi_pos (by linarith)
  have hx4 : x ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'
  have hs1 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.two_le_pi
  have hpi2 := Real.pi_le_four
  have hh' : h = 2 * (2 - Real.sqrt 2) * x := by rw [hh, hxdef]; ring
  have hr' : R - 1 = (6 * Real.sqrt 2 - 8) * x := by rw [hR, hh, hxdef]; ring
  have h0 : 0 < h := by rw [hh']; exact mul_pos (by linarith) hx
  have hr0 : 0 < R - 1 := by rw [hr']; exact mul_pos (by linarith) hx
  have hK' : K = (R - 1) + (R - 1) ^ 2 / 2 := by rw [hK]; ring
  have hK0 : 0 < K := by rw [hK']; positivity
  refine ⟨h0, by linarith, hK0, ?_, ?_⟩
  · have e : K / (R - 1) = (R + 1) / 2 := by
      rw [hK]; field_simp; ring
    rw [e]
    have : Real.sqrt 2 * x ≤ 1.4143 * (Real.pi / 4) := mul_le_mul hs2.le hx4 hx.le (by norm_num)
    have e2 : h + (R + 1) / 2 = 1 + Real.sqrt 2 * x := by
      have : R = 1 + (6 * Real.sqrt 2 - 8) * x := by linarith
      rw [this, hh']; ring
    rw [e2]; linarith
  · have hr1 : R - 1 ≤ 0.4858 * (4 / 4) := by
      rw [hr']
      exact mul_le_mul (by linarith) (by linarith) hx.le (by norm_num)
    have hr2 : (R - 1) ^ 2 ≤ (0.4858 * (4 / 4)) ^ 2 := pow_le_pow_left₀ hr0.le hr1 2
    have hlin : (4 * Real.sqrt 2 - 4) * x ≤ (4 * 1.4143 - 4) * (Real.pi / 4) :=
      mul_le_mul (by linarith) hx4 hx.le (by norm_num)
    have e3 : h + K = (4 * Real.sqrt 2 - 4) * x + (R - 1) ^ 2 / 2 := by
      rw [hK', hr', hh']; ring
    rw [e3]; norm_num at hr2 hlin ⊢; nlinarith

/-- Containment of a greedy step: for `y ∈ [0, π]` and `t ∈ [y, y + h + K/(R - cos y)]`, either `cos t ≤ cos y` or `cos t ≤ 0`. Cases: `t ≤ π` (cosine decreasing on `[0, π]`); otherwise `cos y ≥ 0` (so `y ≤ π/2`, and `t ≤ 2π - y` by `hb1`) or `cos y < 0` (so `y ≥ π/2`, and `t - π ≤ π/2` by `hb2`). Used with `potConvex_q_anti` in `potA_logConvex_on_step` to keep `q(cos t) ≥ 0`. -/
lemma potConvex_cos_contain (h R K y t : ℝ) (hR : 1 < R) (hK : 0 < K)
    (hb1 : h + K / (R - 1) ≤ Real.pi) (hb2 : h + K ≤ Real.pi / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi) (ht0 : y ≤ t) (ht1 : t ≤ y + (h + K / (R - Real.cos y))) :
    Real.cos t ≤ Real.cos y ∨ Real.cos t ≤ 0 := by
  have hpi := Real.pi_pos
  rcases le_or_gt t Real.pi with htp | htp
  · left; exact Real.cos_le_cos_of_nonneg_of_le_pi hy0 htp ht0
  rcases le_or_gt 0 (Real.cos y) with hc | hc
  · -- y ≤ π/2
    left
    have hyh : y ≤ Real.pi / 2 := by
      by_contra hne; push Not at hne
      have := Real.cos_neg_of_pi_div_two_lt_of_lt hne (by linarith)
      linarith
    have hDle : R - 1 ≤ R - Real.cos y := by linarith [Real.cos_le_one y]
    have hA : K / (R - Real.cos y) ≤ K / (R - 1) :=
      div_le_div_of_nonneg_left hK.le (by linarith) hDle
    rw [← Real.cos_two_pi_sub t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith) (by linarith)
  · right
    have hyh : Real.pi / 2 ≤ y := by
      by_contra hne; push Not at hne
      have := Real.cos_pos_of_mem_Ioo ⟨by linarith, hne⟩
      linarith
    have hDle : 1 ≤ R - Real.cos y := by linarith
    have hA : K / (R - Real.cos y) ≤ K := div_le_self hK.le hDle
    have e : Real.cos t = - Real.cos (t - Real.pi) := by rw [Real.cos_sub_pi]; ring
    rw [e, neg_nonpos]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

/-- **`log ∘ potA` is convex on the greedy step** once `q(cos y) ≥ 0`. -/
theorem potA_logConvex_on_step (n : ℕ) (hn : 4 ≤ n) (h R K y : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : 0 ≤ h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K)) :
    ConvexOn ℝ (Set.Icc y (y + (h + K / (R - Real.cos y))))
      (fun t => Real.log (h + K / (R - Real.cos t))) := by
  obtain ⟨h0, hR1, hK0, hb1, hb2⟩ := potConvex_params n hn h R K hh hR hK
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun t _ => (potConvex_hasDeriv_f h R K t h0 hR1 hK0).continuousAt.continuousWithinAt)
    (fun t _ => (potConvex_hasDeriv_f h R K t h0 hR1 hK0).hasDerivWithinAt)
    (fun t _ => (potConvex_hasDeriv_f' h R K t h0 hR1 hK0).hasDerivWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  have hD : 0 < R - Real.cos t := by linarith [Real.cos_le_one t]
  have hE : 0 < h * (R - Real.cos t) + K := by positivity
  rw [potConvex_alg h R K (Real.sin t) (Real.cos t) hD.ne' hE.ne' (Real.sin_sq_add_cos_sq t)]
  have hqt : 0 ≤ h * Real.cos t ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos t +
      (2 * (h * R + K) - K) := by
    rcases potConvex_cos_contain h R K y t hR1 hK0 hb1 hb2 hy0 hyπ ht'.1 ht'.2 with hc | hc
    · exact hq.trans (potConvex_q_anti h R K _ _ h0 hR1 hK0 (Real.neg_one_le_cos t) hc (Real.cos_le_one y))
    · have h00 : (0:ℝ) ≤ h * 0 ^ 3 - (R * (h * R + K) + 2 * h) * 0 + (2 * (h * R + K) - K) := by
        nlinarith [mul_pos h0 (by linarith : (0:ℝ) < R)]
      linarith [potConvex_q_anti h R K _ 0 h0 hR1 hK0 (Real.neg_one_le_cos t) hc (by norm_num)]
  positivity

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
