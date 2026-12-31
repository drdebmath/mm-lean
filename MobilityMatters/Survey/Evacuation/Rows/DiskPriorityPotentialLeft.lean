module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftReach
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBound

@[expose] public section

/-!
# The potential step on the arc where `log ∘ potA` is not convex

For the same parameters as `potA_logConvex_on_step`, the hypothesis `q(cos y) ≤ 0` is
`y ≤ ψ*`. On this arc the step is long and the log-convex chord argument does not apply.
The inequality still holds (the slack is at least about `0.12`, far above the `0.126/n²`
bottleneck near `π`).

Suggested estimate, margin about `0.036` at worst (`n = 8`, `y = ψ*`): prove the step ends
at `z = y + A(y) ≤ 12/5 < π`, and `1 - cos t ≥ (3/10) t²` on `[0, 12/5]` (the minimum of
`(1 - cos t)/t²` there is about `0.302`). Then `A(t) ≤ U(t) = h + K/((R-1) + (3/10) t²)`,
`1/U(t) = (1/h) (1 - K/(K + h(R-1) + h(3/10) t²))`, and `∫ dt/U` is an explicit `arctan`.
With `z - y = A(y)` the lower bound plus the exact `(1/2) log(A(z)/A(y))` stays at least `1`.

Source: [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13; the potential is the
formalisation's device for the servant count (hub tasks 532, 545), not a formula of the paper.

| source | Lean name | status |
| --- | --- | --- |
| `1 - cos t ≥ (3/10) t²` on `[0, 12/5]` (via `1 - cos t = 8 sin² (t/4) cos² (t/4)`) | `one_sub_cos_ge_three_tenths_sq` | PROVED |
| `∫ 1/U` in closed form (arctan antiderivative) | `potLeft_integral_U` | PROVED |
| step end `z ≤ 12/5` | `pot_step_before_reach` | PROVED (subtask 554, `DiskPriorityPotentialLeftReach`) |
| final elementary inequality | `pot_step_before_elementary` | PROVED (subtask 555, `DiskPriorityPotentialLeftBound`) |
| the potential step when `q(cos y) ≤ 0` | `pot_step_before` | PROVED from the lemmas above |
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- `1 - cos t ≥ (3/10) t²` on `[0, 12/5]`. -/
lemma one_sub_cos_ge_three_tenths_sq (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 12 / 5) :
    3 / 10 * t ^ 2 ≤ 1 - Real.cos t := by
  set w := t / 4 with hw
  have ht : t = 2 * (2 * w) := by rw [hw]; ring
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hw1 : w ≤ 3 / 5 := by rw [hw]; linarith
  -- 1 - cos t = 8 sin² w cos² w
  have hid : 1 - Real.cos t = 8 * (Real.sin w ^ 2 * Real.cos w ^ 2) := by
    rw [ht, Real.cos_two_mul, Real.cos_sq', Real.sin_two_mul]; ring
  -- sin w ≥ w - w³/6 ≥ 0
  have hs : w - w ^ 3 / 6 ≤ Real.sin w := by
    rcases hw0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact (Real.sin_gt_sub_cube h0).le
  have hw2 : w ^ 2 ≤ 9 / 25 := by nlinarith
  have hs0 : 0 ≤ w - w ^ 3 / 6 := by nlinarith [mul_le_mul_of_nonneg_left hw2 hw0]
  -- cos (w/4) ≥ 1 - (w/4)²/2
  have hc4 : 1 - w ^ 2 / 32 ≤ Real.cos (w / 4) := by
    have := Real.one_sub_sq_div_two_le_cos (x := w / 4); nlinarith
  have hm1 : 0 ≤ 1 - w ^ 2 / 32 := by nlinarith
  have hc2 : 2 * (1 - w ^ 2 / 32) ^ 2 - 1 ≤ Real.cos (w / 2) := by
    have e : Real.cos (w / 2) = 2 * Real.cos (w / 4) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [e]; nlinarith
  set m := 2 * (1 - w ^ 2 / 32) ^ 2 - 1 with hm
  have hm0 : 9552 / 10000 ≤ m := by rw [hm]; nlinarith
  have hc : 2 * m ^ 2 - 1 ≤ Real.cos w := by
    have e : Real.cos w = 2 * Real.cos (w / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [e]; nlinarith
  have hcw : 8248 / 10000 ≤ Real.cos w := by nlinarith
  have hsw : w * (94 / 100) ≤ Real.sin w := by nlinarith [mul_le_mul_of_nonneg_left hw2 hw0]
  have h1 : (w * (94 / 100)) * (8248 / 10000) ≤ Real.sin w * Real.cos w := by
    apply mul_le_mul hsw hcw (by norm_num) (by linarith)
  have h2 : ((w * (94 / 100)) * (8248 / 10000)) ^ 2 ≤ (Real.sin w * Real.cos w) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [hid, ht]
  nlinarith

/-- Closed form of `∫ 1/U` for `U t = h + K/((R-1) + (3/10) t²)`. -/
lemma potLeft_integral_U (h R K a b : ℝ) (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) :
    (∫ t in a..b, (1 : ℝ) / (h + K / ((R - 1) + 3 / 10 * t ^ 2))) =
      (b - a) / h - K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
        (Real.arctan (b * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
          Real.arctan (a * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) := by
  set E := h * (R - 1) + K with hE
  set F := h * (3 / 10) with hF
  have hE0 : 0 < E := by have : 0 < h * (R - 1) := mul_pos hh (by linarith); linarith
  have hF0 : 0 < F := by positivity
  set κ := Real.sqrt (F / E) with hκ
  have hκ2 : κ ^ 2 = F / E := Real.sq_sqrt (by positivity)
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hEF : Real.sqrt (E * F) = E * κ := by
    rw [hκ, ← Real.sqrt_sq hE0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE0.le]
    congr 1; field_simp
  rw [hEF]
  have hd : ∀ t : ℝ, 0 < (R - 1) + 3 / 10 * t ^ 2 := fun t => by
    have := sq_nonneg t; nlinarith
  let G : ℝ → ℝ := fun x => x / h - K / (h * (E * κ)) * Real.arctan (x * κ)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt G ((1 : ℝ) / (h + K / ((R - 1) + 3 / 10 * x ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => x * κ) κ x := by simpa using (hasDerivAt_id x).mul_const κ
    have h2 := ((hasDerivAt_id x).div_const h).sub (h1.arctan.const_mul (K / (h * (E * κ))))
    convert h2 using 1
    · funext y; simp [G]
    have hdx := hd x
    have hx : 1 + (x * κ) ^ 2 = (E + F * x ^ 2) / E := by
      rw [mul_pow, hκ2]; field_simp
    rw [hx]
    have hEFx : 0 < E + F * x ^ 2 := by positivity
    have hsimp : K / (h * (E * κ)) * (1 / ((E + F * x ^ 2) / E) * κ) =
        K / (h * (E + F * x ^ 2)) := by
      field_simp
    rw [hsimp]
    have hEF2 : E + F * x ^ 2 = h * ((R - 1) + 3 / 10 * x ^ 2) + K := by
      rw [hE, hF]; ring
    rw [hEF2]
    set D := (R - 1) + 3 / 10 * x ^ 2 with hD
    have hD0 : D ≠ 0 := hdx.ne'
    have hHD : h * D + K ≠ 0 := by have : 0 < h * D := mul_pos hh hdx; linarith
    have hA : h + K / D = (h * D + K) / D := by field_simp
    rw [hA, one_div_div]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => (1 : ℝ) / (h + K / ((R - 1) + 3 / 10 * t ^ 2)))
      MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    have hc : Continuous fun t : ℝ => h + K / ((R - 1) + 3 / 10 * t ^ 2) :=
      continuous_const.add (continuous_const.div (by fun_prop) (fun t => (hd t).ne'))
    exact continuous_const.div hc (fun t => by
      have := div_pos hK (hd t); linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G]
  ring

/-- **The potential rises by at least one before the log-convexity threshold.** -/
theorem pot_step_before (n : ℕ) (hn : 4 ≤ n) (h R K y : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (∫ t in y..(y + (h + K / (R - Real.cos y))),
        (1 : ℝ) / (h + K / (R - Real.cos t))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs2 : Real.sqrt 2 < 2 := by
    have hlt : Real.sqrt 2 < Real.sqrt (2 ^ 2) :=
      (Real.sqrt_lt_sqrt_iff (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hlt
  have hs43 : (4 / 3 : ℝ) < Real.sqrt 2 := by
    have hlt : Real.sqrt ((4 / 3 : ℝ) ^ 2) < Real.sqrt 2 :=
      (Real.sqrt_lt_sqrt_iff (sq_nonneg (4 / 3 : ℝ))).2 (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (4 / 3 : ℝ))] at hlt
  have hh0 : 0 < h := by
    rw [hh]; have : 0 < 2 - Real.sqrt 2 := by linarith
    positivity
  have hshift : R - 1 = (6 * Real.sqrt 2 - 8) * Real.pi / (n : ℝ) := by
    rw [hR, hh]; field_simp; ring
  have hR1 : 1 < R := by
    rw [← sub_pos, hshift]
    have : 0 < 6 * Real.sqrt 2 - 8 := by linarith
    positivity
  have hK0 : 0 < K := by rw [hK]; nlinarith
  set z := y + (h + K / (R - Real.cos y)) with hz
  have hyz : y ≤ z := by
    have : 0 < K / (R - Real.cos y) := div_pos hK0 (by linarith [Real.cos_le_one y])
    linarith
  have hz1 : z ≤ 12 / 5 := pot_step_before_reach n hn h R K y hh hR hK hy0 hyπ hq
  have hRc : ∀ t : ℝ, 0 < R - Real.cos t := fun t => by linarith [Real.cos_le_one t]
  have hd : ∀ t : ℝ, 0 < (R - 1) + 3 / 10 * t ^ 2 := fun t => by
    have := sq_nonneg t; nlinarith
  have hcontA : Continuous fun t : ℝ => (1 : ℝ) / (h + K / (R - Real.cos t)) := by
    have hc : Continuous fun t : ℝ => h + K / (R - Real.cos t) :=
      continuous_const.add (continuous_const.div (by fun_prop) (fun t => (hRc t).ne'))
    exact continuous_const.div hc (fun t => by
      have := div_pos hK0 (hRc t); linarith)
  have hcontU : Continuous fun t : ℝ => (1 : ℝ) / (h + K / ((R - 1) + 3 / 10 * t ^ 2)) := by
    have hc : Continuous fun t : ℝ => h + K / ((R - 1) + 3 / 10 * t ^ 2) :=
      continuous_const.add (continuous_const.div (by fun_prop) (fun t => (hd t).ne'))
    exact continuous_const.div hc (fun t => by
      have := div_pos hK0 (hd t); linarith)
  have hmono : (∫ t in y..z, (1 : ℝ) / (h + K / ((R - 1) + 3 / 10 * t ^ 2))) ≤
      ∫ t in y..z, (1 : ℝ) / (h + K / (R - Real.cos t)) := by
    apply intervalIntegral.integral_mono_on hyz (hcontU.intervalIntegrable _ _)
      (hcontA.intervalIntegrable _ _)
    intro t ht
    have hcos := one_sub_cos_ge_three_tenths_sq t (by linarith [ht.1]) (by linarith [ht.2])
    have hle : (R - 1) + 3 / 10 * t ^ 2 ≤ R - Real.cos t := by linarith
    have h1 : K / (R - Real.cos t) ≤ K / ((R - 1) + 3 / 10 * t ^ 2) :=
      div_le_div_of_nonneg_left hK0.le (hd t) hle
    have h2 : 0 < h + K / (R - Real.cos t) := by have := div_pos hK0 (hRc t); linarith
    exact one_div_le_one_div_of_le h2 (by linarith)
  rw [potLeft_integral_U h R K y z hh0 hK0 hR1] at hmono
  have hel := pot_step_before_elementary n hn h R K y hh hR hK hy0 hyπ hq
  have hzy : z - y = h + K / (R - Real.cos y) := by rw [hz]; ring
  rw [hzy] at hmono
  linarith

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
