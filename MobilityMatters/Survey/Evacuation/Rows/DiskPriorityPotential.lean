module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialStep
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialConvex
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeft

@[expose] public section

/-!
# Priority evacuation of the disk: the potential of the servant chains

Hub task 545 (subtask of 532). For the allowance of `DiskPriorityCount.lean` in its regime
`K ≤ R - cos ψ`, `potA h R K ψ = h + K / (R - cos ψ)`, the potential
`potPhi = ∫₀^ψ 1/potA + (log potA)/2` grows by at least `1` over every greedy step
`y ↦ y + potA y` on `[0, π]`, at `h = 2(2 - √2)π/n`.

The step splits on the sign of `q(cos y)`, with `P = h R + K` and
`q(c) = h c³ - (R P + 2 h) c + (2 P - K)`. This is the sign of `(log ∘ potA)''`
(`(log ∘ potA)'' = K q(cos) / (potA² (R - cos)⁴)`). Where `q(cos y) ≥ 0` the step stays
in the log-convex region and the chord comparison applies; where `q(cos y) ≤ 0` the arc is
before that threshold.

Source: [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13 (asymptotic only; here every n ≥ 4).
The potential itself is the formalisation's device for the servant count.

| source | Lean name | status |
| --- | --- | --- |
| Czyzowicz2018Priority Thm 1, pp. 5-13 (potential step, every n ≥ 4) | `pot_step` | PROVED from the three lemmas below |
| log-convex chord comparison | `potIncrement_of_logConvex` | PROVED (subtask 549, `DiskPriorityPotentialStep`) |
| log-convexity of `potA` on the step when `q(cos y) ≥ 0` | `potA_logConvex_on_step` | PROVED (subtask 550, `DiskPriorityPotentialConvex`) |
| the step when `q(cos y) ≤ 0` | `pot_step_before` | PROVED (subtask 551, `DiskPriorityPotentialLeft`) |
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- The allowance in the regime where the queen is still walking: `h + K/(R - cos ψ)`. -/
noncomputable def potA (h R K ψ : ℝ) : ℝ :=
  h + K / (R - Real.cos ψ)

/-- The potential `Φ(ψ) = ∫₀^ψ dt/potA(t) + log(potA ψ)/2`. -/
noncomputable def potPhi (h R K ψ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..ψ, 1 / potA h R K t) + Real.log (potA h R K ψ) / 2

/-- `√2 < 2`. -/
lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have hlt : Real.sqrt 2 < Real.sqrt (2 ^ 2) :=
    (Real.sqrt_lt_sqrt_iff (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hlt

/-- `4/3 < √2`. -/
lemma sqrt_two_gt_four_thirds : (4 / 3 : ℝ) < Real.sqrt 2 := by
  have hlt : Real.sqrt ((4 / 3 : ℝ) ^ 2) < Real.sqrt 2 :=
    (Real.sqrt_lt_sqrt_iff (sq_nonneg (4 / 3 : ℝ))).2 (by norm_num)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (4 / 3 : ℝ))] at hlt

/-- For `n ≥ 4`, the parameters `h = 2(2 - √2)π/n`, `R = 1 + 4(√2 - 1)π/n - h`, `K = (R² - 1)/2` satisfy `0 < h`, `1 < R` and `0 < K`. -/
lemma params_pos (n : ℕ) (hn : 4 ≤ n) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) : 0 < h ∧ 1 < R ∧ 0 < K := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : 0 < 2 - Real.sqrt 2 := by linarith [sqrt_two_lt_two]
  have hh0 : 0 < h := by
    rw [hh]; positivity
  have hshift : R - 1 = (6 * Real.sqrt 2 - 8) * Real.pi / (n : ℝ) := by
    rw [hR, hh]
    field_simp
    ring
  have h6 : 0 < 6 * Real.sqrt 2 - 8 := by linarith [sqrt_two_gt_four_thirds]
  have hR1 : 1 < R := by
    rw [← sub_pos, hshift]
    positivity
  have hK0 : 0 < K := by
    rw [hK]
    nlinarith [hR1]
  exact ⟨hh0, hR1, hK0⟩

/-- The allowance `potA h R K t` is positive for every `t`, given `0 < h`, `0 < K` and `1 < R`. -/
lemma potA_positive (h R K t : ℝ) (hh0 : 0 < h) (hK0 : 0 < K) (hR1 : 1 < R) :
    0 < potA h R K t := by
  unfold potA
  have hden : 0 < R - Real.cos t := by linarith [Real.cos_le_one t]
  positivity

/-- `potA h R K` is continuous when `1 < R` (so that `R - cos t` never vanishes). -/
lemma potA_continuous (h R K : ℝ) (hR1 : 1 < R) : Continuous (potA h R K) := by
  unfold potA
  refine continuous_const.add (continuous_const.div (continuous_const.sub Real.continuous_cos) ?_)
  intro t
  exact ne_of_gt (by linarith [Real.cos_le_one t, hR1])

/-- `t ↦ 1 / potA h R K t` is continuous, given `0 < h`, `0 < K` and `1 < R`. -/
lemma inv_potA_continuous (h R K : ℝ) (hh0 : 0 < h) (hK0 : 0 < K) (hR1 : 1 < R) :
    Continuous (fun t => 1 / potA h R K t) :=
  continuous_const.div (potA_continuous h R K hR1) fun t => (potA_positive h R K t hh0 hK0 hR1).ne'

/-- `t ↦ 1 / potA h R K t` is interval integrable on every `[a, b]`, given `0 < h`, `0 < K` and `1 < R`. -/
lemma inv_potA_integrable (h R K a b : ℝ) (hh0 : 0 < h) (hK0 : 0 < K) (hR1 : 1 < R) :
    IntervalIntegrable (fun t => 1 / potA h R K t) MeasureTheory.volume a b :=
  (inv_potA_continuous h R K hh0 hK0 hR1).intervalIntegrable a b

/-- The potential difference `potPhi z - potPhi y` equals `∫_y^z 1/potA + (log potA z - log potA y)/2`, given `0 < h`, `0 < K` and `1 < R`. -/
lemma potPhi_difference (h R K y z : ℝ) (hh0 : 0 < h) (hK0 : 0 < K) (hR1 : 1 < R) :
    potPhi h R K z - potPhi h R K y =
      (∫ t in y..z, 1 / potA h R K t) +
        (Real.log (potA h R K z) - Real.log (potA h R K y)) / 2 := by
  unfold potPhi
  have hsub := intervalIntegral.integral_interval_sub_left
    (inv_potA_integrable h R K 0 z hh0 hK0 hR1)
    (inv_potA_integrable h R K 0 y hh0 hK0 hR1)
  linarith

/-- **One greedy step raises the potential by at least one**, for every `n ≥ 4` at
`h = 2(2 - √2)π/n`, `R = 1 + 4(√2 - 1)π/n - h`, `K = (R² - 1)/2`, and every `y ∈ [0, π]`. -/
theorem pot_step (n : ℕ) (hn : 4 ≤ n) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) (y : ℝ) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi) :
    potPhi h R K y + 1 ≤ potPhi h R K (y + potA h R K y) := by
  rcases params_pos n hn h R K hh hR hK with ⟨hh0, hR1, hK0⟩
  have hAy : 0 < potA h R K y := potA_positive h R K y hh0 hK0 hR1
  have hAz : 0 < potA h R K (y + potA h R K y) :=
    potA_positive h R K (y + potA h R K y) hh0 hK0 hR1
  have hsub := potPhi_difference h R K y (y + potA h R K y) hh0 hK0 hR1
  have hlog : Real.log (potA h R K (y + potA h R K y) / potA h R K y) =
      Real.log (potA h R K (y + potA h R K y)) - Real.log (potA h R K y) :=
    Real.log_div hAz.ne' hAy.ne'
  by_cases hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
      (2 * (h * R + K) - K) ≤ 0
  · have hineq : 1 ≤ (∫ t in y..(y + potA h R K y), 1 / potA h R K t) +
        Real.log (potA h R K (y + potA h R K y) / potA h R K y) / 2 := by
      simpa [potA] using pot_step_before n hn h R K y hh hR hK hy0 hyπ hq
    rw [hlog] at hineq
    linarith
  · push Not at hq
    have hq0 : 0 ≤ h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) := hq.le
    have hconv : ConvexOn ℝ (Set.Icc y (y + potA h R K y)) (fun t => Real.log (potA h R K t)) := by
      simpa [potA] using potA_logConvex_on_step n hn h R K y hh hR hK hy0 hyπ hq0
    have hineq := potIncrement_of_logConvex (potA h R K) y
      (fun t _ _ => potA_positive h R K t hh0 hK0 hR1)
      (potA_continuous h R K hR1).continuousOn hconv hAy
    rw [hlog] at hineq
    linarith

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
