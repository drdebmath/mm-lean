module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import MobilityMatters.Survey.Evacuation.Shared.PotlbCoefMulSlope
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundTools
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundSmall
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundMid
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundLarge

@[expose] public section

/-!
# The elementary inequality behind the potential step before the threshold

Subtask of hub task 551 (`pot_step_before`, `DiskPriorityPotentialLeft.lean`). With
`A(t) = h + K/(R - cos t)`, `z = y + A(y)`, `E = h(R-1) + K`, `F = (3/10) h` and
`U(t) = h + K/((R-1) + (3/10) t²)`, the parent proves `∫_y^z 1/A ≥ ∫_y^z 1/U` and
`∫_y^z 1/U = (z-y)/h - K/(h√(EF)) (arctan(z√(F/E)) - arctan(y√(F/E)))`.
This file states that this lower bound plus `log(A(z)/A(y))/2` is at least `1`, for
`h = 2(2-√2)π/n`, `R = 1 + 4(√2-1)π/n - h`, `K = (R²-1)/2`, `n ≥ 4`, `y ∈ [0, π]` and
`q(cos y) ≤ 0`. Numerically the margin is at least about `0.036` (worst near `n = 8..9` at
`y = ψ*`, `q(cos ψ*) = 0`); `0.050` at `n = 4`; it grows with `n`.

Proof: by the range of `n`. `n ≥ 600` is proved here; `4 ≤ n ≤ 10`, `11 ≤ n ≤ 40` and
`41 ≤ n ≤ 599` are proved in the subtask files below (numerical interval checks). For `n ≥ 600`:
`q(cos y) ≤ 0` gives `1 - cos y ≤ R - 1`, hence `A(y) ≥ 1/2`; `arctan` is subadditive on
`[0, ∞)` and `1`-Lipschitz, so `arctan(κz) - arctan(κy) ≤ arctan(κ/2) + κ(A(y) - 1/2)`, and
`arctan(κ/2)` is bounded by its Taylor polynomial; `A(z) ≥ h`, `log A(y) ≤ A(y) - 1` and
`log h ≥ -3 - e⁻⁴/h` close it (the left side is at least about `0.0264/h - 1.5`).

Source: [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13; the potential is the
formalisation's device (hub tasks 532, 545, 551), not a numbered formula of the paper.

| source | Lean name | status |
| --- | --- | --- |
| `q(cos y) ≤ 0 ⇒ 1 - cos y ≤ R - 1` | `potLB_one_sub_cos_le_r` | PROVED |
| `arctan (p + q) ≤ arctan p + arctan q`, `p, q ≥ 0` | `potLB_arctan_add_le` | PROVED |
| the inequality for `n ≥ 600` | `pot_step_before_elementary_asymp` | PROVED (uses `arctan_le_taylor9`, Tools subtask) |
| polynomial bounds for `arctan`, `cos`, `log`; sharper arc bound | `DiskPriorityPotentialLeftBoundTools` | PROVED (subtask 559) |
| the inequality for `4 ≤ n ≤ 10` | `pot_step_before_elementary_small` | PROVED (subtask 560) |
| the inequality for `11 ≤ n ≤ 40` | `pot_step_before_elementary_mid` | PROVED (subtask 561) |
| the inequality for `41 ≤ n ≤ 599` | `pot_step_before_elementary_large` | PROVED (subtask 562) |
| the inequality for every `n ≥ 4` | `pot_step_before_elementary` | PROVED from the five pieces |

-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- Subadditivity of `arctan` on `[0, ∞)`. -/
lemma potLB_arctan_add_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.arctan (p + q) ≤ Real.arctan p + Real.arctan q := by
  rcases lt_or_ge (p * q) 1 with hpq | hpq
  · rw [Real.arctan_add hpq]
    apply Real.arctan_mono
    have h1 : 0 < 1 - p * q := by linarith
    rw [le_div_iff₀ h1]
    nlinarith [mul_nonneg hp hq, mul_nonneg (add_nonneg hp hq) (mul_nonneg hp hq)]
  · have hp0 : 0 < p := by
      rcases hp.eq_or_lt with h | h
      · rw [← h] at hpq; simp at hpq; linarith
      · exact h
    have hq' : p⁻¹ ≤ q := by
      rw [inv_le_iff_one_le_mul₀' hp0]; linarith
    have h2 : Real.arctan p⁻¹ ≤ Real.arctan q := Real.arctan_mono hq'
    rw [Real.arctan_inv_of_pos hp0] at h2
    have h3 := Real.arctan_lt_pi_div_two (p + q)
    linarith

/-- `1 - cos y ≤ R - 1` on the arc `q(cos y) ≤ 0`. -/
lemma potLB_one_sub_cos_le_r (h R K c : ℝ) (hh : 0 < h) (hR : 1 < R)
    (hK : K = (R ^ 2 - 1) / 2) (hc1 : c ≤ 1) (hc2 : -1 ≤ c)
    (hq : h * c ^ 3 - (R * (h * R + K) + 2 * h) * c + (2 * (h * R + K) - K) ≤ 0) :
    1 - c ≤ R - 1 := by
  set r := R - 1 with hr
  set s := 1 - c with hs
  have hr0 : 0 < r := by rw [hr]; linarith
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs2 : s ≤ 2 := by rw [hs]; linarith
  have hR' : R = 1 + r := by rw [hr]; ring
  have hc' : c = 1 - s := by rw [hs]; ring
  rw [hc', hK, hR'] at hq
  by_contra hcon
  replace hcon := lt_of_not_ge hcon
  have key : 2 * (h * (1 - s) ^ 3 - ((1 + r) * (h * (1 + r) + ((1 + r) ^ 2 - 1) / 2) + 2 * h) * (1 - s) +
      (2 * (h * (1 + r) + ((1 + r) ^ 2 - 1) / 2) - ((1 + r) ^ 2 - 1) / 2)) =
      -2 * h * r ^ 2 - r ^ 3 - 2 * r ^ 2 +
        s * (2 * h * r ^ 2 + 4 * h * r + r ^ 3 + 3 * r ^ 2 + 2 * r) + 2 * h * s ^ 2 * (3 - s) := by
    ring
  have h1 : 0 ≤ 2 * h * s ^ 2 * (3 - s) := by
    have : 0 ≤ 3 - s := by linarith
    positivity
  have h2 : r * (2 * h * r ^ 2 + 4 * h * r + r ^ 3 + 3 * r ^ 2 + 2 * r) <
      s * (2 * h * r ^ 2 + 4 * h * r + r ^ 3 + 3 * r ^ 2 + 2 * r) := by
    apply mul_lt_mul_of_pos_right hcon; positivity
  have h3 : 0 < r ^ 2 * (2 * h * r + 2 * h + r ^ 2 + 2 * r) := by positivity
  nlinarith

/-- `C0 · κ = K/(hE)` for the arctan coefficient and slope (thin alias of
`MobilityMatters.Survey.Evacuation.Shared.potlb_coef_mul_slope`). -/
lemma potLB_coef_mul_slope (h K E F : ℝ) (hE : 0 < E) (hF : 0 < F) :
    K / (h * Real.sqrt (E * F)) * Real.sqrt (F / E) = K / (h * E) :=
  MobilityMatters.Survey.Evacuation.Shared.potlb_coef_mul_slope h K E F hE hF

/-- Numerical bounds for `n ≥ 600`, in terms of `h` and `r = R - 1 ≈ (√2 - 1) h`. -/
lemma potLB_lam_lo (h r : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 0.00616) (hr0 : 0 < r) :
    0.99384 ≤ (r * (r + 2) / 2) / (h * r + r * (r + 2) / 2) := by
  rw [le_div_iff₀ (by positivity)]
  have hb : 0 ≤ 0.00616 * (r + 2) / 2 - 0.99384 * h := by nlinarith
  nlinarith [mul_nonneg hr0.le hb]

/-- For `h, r > 0`, the ratio `(r (r+2)/2) / (h r + r (r+2)/2)` is at most `1`. -/
lemma potLB_lam_hi (h r : ℝ) (hh0 : 0 < h) (hr0 : 0 < r) :
    (r * (r + 2) / 2) / (h * r + r * (r + 2) / 2) ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith [mul_pos hh0 hr0]

/-- Lower bound `0.7188` for `h (3/10) / (h r + r (r+2)/2)`, given `0 < h ≤ 0.00616`, `r > 0` and `r ≤ 0.41422 h`. -/
lemma potLB_k2_lo (h r : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 0.00616) (hr0 : 0 < r)
    (hrhi : r ≤ 0.41422 * h) :
    0.7188 ≤ h * (3 / 10) / (h * r + r * (r + 2) / 2) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : r * (h + 1 + r / 2) ≤ 0.41422 * h * 1.00744 :=
    mul_le_mul hrhi (by nlinarith) (by positivity) (by positivity)
  nlinarith

/-- Upper bound `0.7243` for `h (3/10) / (h r + r (r+2)/2)`, given `h, r > 0` and `0.41421 h ≤ r`. -/
lemma potLB_k2_hi (h r : ℝ) (hh0 : 0 < h) (hr0 : 0 < r) (hrlo : 0.41421 * h ≤ r) :
    h * (3 / 10) / (h * r + r * (r + 2) / 2) ≤ 0.7243 := by
  rw [div_le_iff₀ (by positivity)]
  have h1 : 0.41421 * h * 1 ≤ r * (h + 1 + r / 2) :=
    mul_le_mul hrlo (by nlinarith) (by norm_num) hr0.le
  nlinarith

/-- For `u ∈ [0.7188, 0.7243]`, the polynomial `u/24 - u²/160 + u³/896 - u⁴/4608` is at least `0.02667`. -/
lemma potLB_Q (u : ℝ) (hu1 : 0.7188 ≤ u) (hu2 : u ≤ 0.7243) :
    0.02667 ≤ u / 24 - u ^ 2 / 160 + u ^ 3 / 896 - u ^ 4 / 4608 := by
  have h3 : 0 ≤ u ^ 3 * (1 / 896 - u / 4608) := by
    apply mul_nonneg (by positivity); linarith
  nlinarith [mul_le_mul hu2 hu2 (by linarith) (by norm_num : (0 : ℝ) ≤ 0.7243)]

/-- With `h > 0`, `a ≥ 1/2`, `lam ∈ [0.99384, 1]` and `1/2 - Q ≥ 0.02667`, we get `0.0264 / h ≤ a / h - lam / h * (Q + (a - 1/2))`. -/
lemma potLB_main_term (h a lam Q : ℝ) (hh0 : 0 < h) (ha : 1 / 2 ≤ a) (hl0 : 0.99384 ≤ lam)
    (hl1 : lam ≤ 1) (hQ : 0.02667 ≤ 1 / 2 - Q) :
    0.0264 / h ≤ a / h - lam / h * (Q + (a - 1 / 2)) := by
  have e : a / h - lam / h * (Q + (a - 1 / 2)) = (a - lam * (Q + (a - 1 / 2))) / h := by
    field_simp
  rw [e, div_le_div_iff_of_pos_right hh0]
  nlinarith [mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℝ) ≤ 1 - lam),
    mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ lam)]

/-- For `0 < h ≤ 0.00616` and `r ≤ 0.41422 h`, `1 ≤ 0.0264 / h + (-3 - 1/(54 h) - (h + r/2)) / 2`: the arctan and log estimates together reach `1`. -/
lemma potLB_final (h r : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 0.00616) (hr : r ≤ 0.41422 * h) :
    1 ≤ 0.0264 / h + (-3 - 1 / (54 * h) - (h + r / 2)) / 2 := by
  have e : 0.0264 / h + (-3 - 1 / (54 * h) - (h + r / 2)) / 2 =
      (0.0264 - 1 / 108) / h - 3 / 2 - (h + r / 2) / 2 := by field_simp; ring
  rw [e]
  have : 2.7 ≤ (0.0264 - 1 / 108) / h := by
    rw [le_div_iff₀ hh0]; nlinarith
  linarith

/-- For `h > 0`, `-3 - 1/(54 h) ≤ log h`, from `log x ≤ x - 1` at `x = e⁻⁴/h` and `e⁴ ≥ 54`. -/
lemma potLB_log_ge (h : ℝ) (hh0 : 0 < h) : -3 - 1 / (54 * h) ≤ Real.log h := by
  have he4 : (54 : ℝ) ≤ Real.exp 4 := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have := Real.exp_one_gt_d9
    nlinarith [pow_le_pow_left₀ (by norm_num) this.le 4]
  have hx0 : 0 < h⁻¹ * Real.exp (-4) := by positivity
  have h1 := Real.log_le_sub_one_of_pos hx0
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv] at h1
  have h2 : h⁻¹ * Real.exp (-4) ≤ 1 / (54 * h) := by
    rw [Real.exp_neg, ← mul_inv, one_div]
    apply inv_anti₀ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left he4 hh0.le]
  linarith

/-- The large-`n` case, `n ≥ 600`. -/
theorem pot_step_before_elementary_asymp (n : ℕ) (hn : 600 ≤ n) (h R K y : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) (hy0 : 0 ≤ y) (_hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  -- numerical constants
  have hn' : (600 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2lo : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2hi : Real.sqrt 2 < 1.41422 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set ε := Real.pi / (n : ℝ) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 3.15 / 600 := by
    rw [hε, div_le_div_iff₀ hnpos (by norm_num)]; nlinarith
  have hh' : h = 2 * (2 - Real.sqrt 2) * ε := by rw [hh, hε]; ring
  set r := R - 1 with hr
  have hr' : r = (Real.sqrt 2 - 1) * h := by
    rw [hr, hR, hh', hε]; ring_nf; rw [hs2sq]; ring
  have hh0 : 0 < h := by rw [hh']; apply mul_pos _ hε0; nlinarith
  have hh1 : h ≤ 0.00616 := by rw [hh']; nlinarith
  have hr0 : 0 < r := by rw [hr']; apply mul_pos _ hh0; linarith
  have hrlo : 0.41421 * h ≤ r := by rw [hr']; nlinarith
  have hrhi : r ≤ 0.41422 * h := by rw [hr']; nlinarith
  have hR1 : 1 < R := by linarith
  have hRr : R = 1 + r := by rw [hr]; ring
  have hKr : K = r * (r + 2) / 2 := by rw [hK, hRr]; ring
  have hK0 : 0 < K := by rw [hKr]; positivity
  -- the arc bound
  set c := Real.cos y with hc
  have hc1 : c ≤ 1 := Real.cos_le_one y
  have hcm1 : -1 ≤ c := Real.neg_one_le_cos y
  have hsr : 1 - c ≤ r := potLB_one_sub_cos_le_r h R K c hh0 hR1 hK hc1 hcm1 hq
  -- the step length a = A(y)
  set a := h + K / (R - c) with ha
  have hD0 : 0 < R - c := by linarith
  have hDhi : R - c ≤ 2 * r := by linarith
  have hDlo : r ≤ R - c := by linarith
  have ha_lo : 1 / 2 ≤ a := by
    have : K / (2 * r) ≤ K / (R - c) := div_le_div_of_nonneg_left hK0.le hD0 hDhi
    have e : K / (2 * r) = (r + 2) / 4 := by rw [hKr]; field_simp; ring
    rw [ha]; linarith
  have ha_hi : a ≤ h + (r + 2) / 2 := by
    have : K / (R - c) ≤ K / r := div_le_div_of_nonneg_left hK0.le hr0 hDlo
    have e : K / r = (r + 2) / 2 := by rw [hKr]; field_simp
    rw [ha]; linarith
  have ha0 : 0 < a := by linarith
  -- the end of the step
  set z := y + a with hz
  set b := h + K / (R - Real.cos z) with hb
  have hb_lo : h ≤ b := by
    have : 0 ≤ K / (R - Real.cos z) := by
      apply div_nonneg hK0.le; linarith [Real.cos_le_one z]
    rw [hb]; linarith
  -- arctan coefficients
  set E := h * (R - 1) + K with hE
  set F := h * (3 / 10) with hF
  have hE0 : 0 < E := by rw [hE, ← hr]; positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  set κ := Real.sqrt (F / E) with hκ
  set C0 := K / (h * Real.sqrt (E * F)) with hC0
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  have hC0κ : C0 * κ = K / (h * E) := potLB_coef_mul_slope h K E F hE0 hF0
  have hκsq : κ ^ 2 = F / E := Real.sq_sqrt (by positivity)
  -- arctan difference ≤ arctan (κ/2) + κ (a - 1/2)
  have hdiff : Real.arctan (z * κ) - Real.arctan (y * κ) ≤
      (κ / 2 - (κ / 2) ^ 3 / 3 + (κ / 2) ^ 5 / 5 - (κ / 2) ^ 7 / 7 + (κ / 2) ^ 9 / 9) +
        κ * (a - 1 / 2) := by
    have e1 : z * κ = y * κ + a * κ := by rw [hz]; ring
    have s1 := potLB_arctan_add_le (mul_nonneg hy0 hκ0) (mul_nonneg ha0.le hκ0)
    have e2 : a * κ = κ / 2 + κ * (a - 1 / 2) := by ring
    have s2 := potLB_arctan_add_le (p := κ / 2) (q := κ * (a - 1 / 2)) (by positivity)
      (mul_nonneg hκ0 (by linarith))
    have s3 := Real.arctan_le_self (mul_nonneg hκ0 (by linarith : (0 : ℝ) ≤ a - 1 / 2))
    have s4 := arctan_le_taylor9 (x := κ / 2) (by positivity)
    rw [e1, e2]; rw [e2] at s1; linarith
  -- the subtracted arctan term
  set Q := 1 / 2 - κ ^ 2 / 24 + κ ^ 4 / 160 - κ ^ 6 / 896 + κ ^ 8 / 4608 with hQ
  have hT : κ / 2 - (κ / 2) ^ 3 / 3 + (κ / 2) ^ 5 / 5 - (κ / 2) ^ 7 / 7 + (κ / 2) ^ 9 / 9 =
      κ * Q := by rw [hQ]; ring
  set lam := K / E with hlam
  have hKE : K = r * (r + 2) / 2 ∧ E = h * r + r * (r + 2) / 2 := by
    refine ⟨hKr, ?_⟩; rw [hE, ← hr, hKr]
  have hlam1 : lam ≤ 1 := by rw [hlam, hKE.1, hKE.2]; exact potLB_lam_hi h r hh0 hr0
  have hlamlo : 0.99384 ≤ lam := by rw [hlam, hKE.1, hKE.2]; exact potLB_lam_lo h r hh0 hh1 hr0
  have hCl : C0 * κ = lam / h := by rw [hC0κ, hlam]; field_simp
  have ht2 : C0 * (Real.arctan (z * κ) - Real.arctan (y * κ)) ≤ lam / h * (Q + (a - 1 / 2)) := by
    have := mul_le_mul_of_nonneg_left hdiff hC00
    rw [hT] at this
    calc _ ≤ _ := this
      _ = C0 * κ * (Q + (a - 1 / 2)) := by ring
      _ = _ := by rw [hCl]
  have hk2lo : 0.7188 ≤ κ ^ 2 := by
    rw [hκsq, hKE.2, hF]; exact potLB_k2_lo h r hh0 hh1 hr0 hrhi
  have hk2hi : κ ^ 2 ≤ 0.7243 := by
    rw [hκsq, hKE.2, hF]; exact potLB_k2_hi h r hh0 hr0 hrlo
  have hQb : 0.02667 ≤ 1 / 2 - Q := by
    have := potLB_Q (κ ^ 2) hk2lo hk2hi
    have e : 1 / 2 - Q = κ ^ 2 / 24 - (κ ^ 2) ^ 2 / 160 + (κ ^ 2) ^ 3 / 896 - (κ ^ 2) ^ 4 / 4608 := by
      rw [hQ]; ring
    rw [e]; exact this
  have ht12 : 0.0264 / h ≤ a / h - C0 * (Real.arctan (z * κ) - Real.arctan (y * κ)) := by
    have := potLB_main_term h a lam Q hh0 ha_lo hlamlo hlam1 hQb
    linarith
  -- the log term
  have hlogh := potLB_log_ge h hh0
  have hloga : Real.log a ≤ h + r / 2 := by
    have := Real.log_le_sub_one_of_pos ha0; linarith
  have hlogb : Real.log h ≤ Real.log b := Real.log_le_log hh0 hb_lo
  have hlog : -3 - 1 / (54 * h) - (h + r / 2) ≤ Real.log (b / a) := by
    rw [Real.log_div (by linarith) ha0.ne']; linarith
  have hfin := potLB_final h r hh0 hh1 hrhi
  linarith

/-- **The elementary inequality** closing `pot_step_before`. -/
theorem pot_step_before_elementary (n : ℕ) (hn : 4 ≤ n) (h R K y : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  rcases le_or_gt n 10 with h10 | h10
  · exact pot_step_before_elementary_small n hn h10 h R K y hh hR hK hy0 hyπ hq
  rcases le_or_gt n 40 with h40 | h40
  · exact pot_step_before_elementary_mid n h10 h40 h R K y hh hR hK hy0 hyπ hq
  rcases le_or_gt n 599 with h599 | h599
  · exact pot_step_before_elementary_large n h40 h599 h R K y hh hR hK hy0 hyπ hq
  exact pot_step_before_elementary_asymp n h599 h R K y hh hR hK hy0 hyπ hq

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
