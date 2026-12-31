module

public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Priority evacuation of the disk: first servant and servant count, n ≥ 13

Hub task 532 (subtask 547). At `h = 2(2 - √2)π/n` the allowance of `DiskPriorityCount.lean` is
`h + (if K ≤ R - cos ψ then K/(R - cos ψ) else R - √(2 - 2 cos ψ))`. This file supplies the start
`y₁` of the greedy chain (the first servant covers `[0, y₁]`), the validity of the greedy steps
`y ↦ y + potA y` from `y₁` on, and the count: the potential `potPhi` (whose increments over a step
are at least `1`, `DiskPriorityPotential.lean`) stays below the level reached by `n/2` servants on
`[y₁, π)` (even `n`), resp. a point at the level of `(n - 1)/2` servants satisfies `2z + potA z ≥ 2π`
(odd `n`). The closed form of `∫ 1/potA` is `DiskPriorityPotentialIntegral.lean`.

| Source | Lean | Status |
|---|---|---|
| [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13: first servant, greedy steps and servant count, here for every `n ≥ 13` | `count_large` | PROVED (uniform analysis + six rational certificates `cl_case1` … `cl_case6`) |

Method. Start `y₁ = (C K)^(1/3)` with `C = 11.39` (`y₁ ≈ 2.25 K^(1/3)`).
* `∫₀^π 1/potA = π/h - Kπ/(h√(P² - h²))`, `P = hR + K` (`cl_int_pi`, limit of `integral_inv_potA`).
  With `x = π/n` and `σ = √2`, `(σ - 1)²(P² - h²) - K² = 16x³((58 - 41σ) + (338σ - 478)x)`, so
  `∫₀^π 1/potA ≤ n/2 + πβ/(4 - 2√2)` from one rational check per block (`cl_U`).
* Scaled data `h/y₁`, `(R - 1)/y₁²`, `y₁²`, `y₁` are bounded by comparing cubes, polynomially in `x`
  (`cl_bHY`, `cl_bHL`, `cl_bDH`, `cl_bDL`, `cl_bYH`).
* `K sin ψ ≤ (R - cos ψ)²` on `[y₁, 2π - y₁]` by half angles (`cl_lip`), so `ψ + potA ψ` and `potPhi`
  are monotone there (`cl_mono_g`, `cl_mono_phi`); the `if` regime holds on `[y₁, 2π - y₁]`; this
  gives the greedy steps. The first servant (`cl_valley`): a cubic in `v = ψ/y₁` (by `nlinarith`)
  in the `if` regime, `√(2 - 2 cos ψ) ≤ ψ` and `y₁ ≤ h + R` otherwise.
* Count: `potPhi π - potPhi y₁ ≤ n/2 - 1 - 1/100` (`cl_phipi`) from `cl_U`, left Riemann sums of
  `1/potA` on `[0, y₁]` with 24 cells (`cl_riemann`, `cl_S`; `1 - cos t ≥ (t²/2)(1 - t²/24)²`) and
  `log t ≤ t - 1`. Even `n`: `potPhi z ≤ potPhi π`. Odd `n` (`cl_odd`): below `w = π - potA(π)/2`
  the potential is short of the `(n - 1)/2` level, and every `z ≥ w` has `2z + potA z ≥ 2π`.
* Blocks of `n` (`cl_block`): `13-14, 15-18, 19-29, 30-86, 87-336, ≥ 337`, with `π ∈ (3.141592, 3.141593)`
  and `√2 ∈ [1.414213562, 1.414213563]`. Generator (python, exact fractions):
  `ownscratch/lane1/t547/{gen,emit}.py`.

Source: [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13 (asymptotic only; here every n).
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- The allowance `potA h R K x = h + K / (R - Real.cos x)` is positive at every `x`, given `hh : 0 < h`, `hK : 0 < K` and `hR : 1 < R`. The last hypothesis keeps `R - Real.cos x` positive, since `Real.cos x ≤ 1`; the term `K / (R - Real.cos x)` is then positive and is added to the positive `h`. -/
theorem cl_A_pos {h R K : ℝ} (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) (x : ℝ) :
    0 < potA h R K x := by
  unfold potA
  have : 0 < R - Real.cos x := by linarith [Real.cos_le_one x]
  positivity

/-- The allowance `potA h R K` is continuous, given only `hR : 1 < R`. That hypothesis keeps `R - Real.cos t` nonzero for every `t`, since `Real.cos t ≤ 1`, so `potA h R K t = h + K / (R - Real.cos t)` is a sum and quotient of continuous functions. No sign hypothesis on `h` or `K` is needed. -/
theorem cl_A_cont {h R K : ℝ} (hR : 1 < R) : Continuous (potA h R K) := by
  unfold potA
  exact continuous_const.add (continuous_const.div (continuous_const.sub Real.continuous_cos)
    (fun t => by linarith [Real.cos_le_one t]))

/-- The reciprocal `t ↦ 1 / potA h R K t` is continuous, given `hh : 0 < h`, `hK : 0 < K` and `hR : 1 < R`. Continuity of `potA h R K` comes from `cl_A_cont`, and `cl_A_pos` shows the denominator never vanishes. -/
theorem cl_inv_cont {h R K : ℝ} (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) :
    Continuous (fun t => 1 / potA h R K t) :=
  continuous_const.div (cl_A_cont hR) (fun t => (cl_A_pos hh hK hR t).ne')

/-- The reciprocal `t ↦ 1 / potA h R K t` is interval integrable with respect to `MeasureTheory.volume` between any `a` and `b`, given `hh : 0 < h`, `hK : 0 < K` and `hR : 1 < R`. This is the interval-integrability form of the continuity proved by `cl_inv_cont`; no order relation between `a` and `b` is assumed. -/
theorem cl_ii {h R K : ℝ} (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) (a b : ℝ) :
    IntervalIntegrable (fun t => 1 / potA h R K t) MeasureTheory.volume a b :=
  (cl_inv_cont hh hK hR).intervalIntegrable a b

/-- `∫₀^π 1/potA` in closed form (limit of `integral_inv_potA` at `π`). -/
theorem cl_int_pi {h R K : ℝ} (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) :
    (∫ t in (0 : ℝ)..Real.pi, 1 / potA h R K t) =
      Real.pi / h - K * Real.pi / (h * Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) := by
  set G : ℝ → ℝ := fun ψ => ∫ t in (0 : ℝ)..ψ, 1 / potA h R K t with hGdef
  set τ := Real.sqrt ((h * R + K + h) / (h * R + K - h)) with hτdef
  set s := Real.sqrt ((h * R + K) ^ 2 - h ^ 2) with hsdef
  have hG : Continuous G :=
    intervalIntegral.continuous_primitive (fun a b => cl_ii hh hK hR a b) 0
  have hτ : 0 < τ := by
    apply Real.sqrt_pos.2
    apply div_pos <;> nlinarith
  have h1 : Filter.Tendsto (fun ψ : ℝ => ψ / 2) (nhdsWithin Real.pi (Set.Iio Real.pi))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((continuous_id.div_const 2).tendsto Real.pi).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ψ hψ
      simp only [Set.mem_Iio] at hψ ⊢
      linarith
  have h2 := (Real.tendsto_tan_pi_div_two.comp h1).const_mul_atTop hτ
  have h3 := (Real.tendsto_arctan_atTop.comp h2).mono_right nhdsWithin_le_nhds
  have h4 : Filter.Tendsto (fun ψ : ℝ => ψ / h) (nhdsWithin Real.pi (Set.Iio Real.pi))
      (nhds (Real.pi / h)) :=
    ((continuous_id.div_const h).tendsto Real.pi).mono_left nhdsWithin_le_nhds
  have hF : Filter.Tendsto
      (fun ψ => ψ / h - 2 * K / (h * s) * Real.arctan (τ * Real.tan (ψ / 2)))
      (nhdsWithin Real.pi (Set.Iio Real.pi))
      (nhds (Real.pi / h - 2 * K / (h * s) * (Real.pi / 2))) :=
    h4.sub (h3.const_mul _)
  have hGF : (fun ψ => ψ / h - 2 * K / (h * s) * Real.arctan (τ * Real.tan (ψ / 2)))
      =ᶠ[nhdsWithin Real.pi (Set.Iio Real.pi)] G := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with ψ hψ
    exact (integral_inv_potA h R K ψ hh hK hR hψ.1.le hψ.2).symm
  have hlim : Filter.Tendsto G (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds (G Real.pi)) :=
    (hG.tendsto _).mono_left nhdsWithin_le_nhds
  have he := tendsto_nhds_unique hlim (hF.congr' hGF)
  change G Real.pi = _
  rw [he]
  ring

/-- The first-order count: `∫₀^π 1/potA ≤ n/2 + πβ/(4 - 2√2)` from one polynomial check. -/
theorem cl_U (n : ℕ) (hn : 1 ≤ n) (h R K β σl σh xlo xhi : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) (hσl : σl ≤ Real.sqrt 2) (hσh : Real.sqrt 2 ≤ σh)
    (hxl : xlo ≤ Real.pi / n) (hxh : Real.pi / n ≤ xhi) (hxl0 : 0 ≤ xlo) (hβ : 0 ≤ β)
    (hc0 : 0 ≤ 160 * σl - 224) (hc0' : 0 ≤ 272 - 192 * σh) (hc0'' : 0 ≤ 338 * σh - 478)
    (hc1 : 0 ≤ 2 * (σl - 1) - β * xhi)
    (hc2 : 16 * ((58 - 41 * σl) + (338 * σh - 478) * xhi) ≤
      β * (2 * (σl - 1) - β * xhi) *
        (24 - 16 * σh + xlo * (160 * σl - 224) + xlo ^ 2 * (272 - 192 * σh)))
    (_hs0 : 0 < 24 - 16 * σh) :
    Real.pi / h - K * Real.pi / (h * Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) ≤
      (n : ℝ) / 2 + Real.pi * β / (4 - 2 * Real.sqrt 2) := by
  set σ := Real.sqrt 2 with hσdef
  have hσ2 : σ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set x := Real.pi / (n : ℝ) with hxdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 < x := div_pos Real.pi_pos hn0
  have hpix : Real.pi = n * x := by rw [hxdef]; field_simp
  have hσ1 : 1.4 < σ := by
    rw [hσdef]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hσ1' : σ < 1.5 := by
    rw [hσdef, Real.sqrt_lt' (by norm_num)]; norm_num
  have ha : 0 < 4 - 2 * σ := by linarith
  have hhx : h = (4 - 2 * σ) * x := by rw [hh, hxdef]; ring
  have hRx : R = 1 + (6 * σ - 8) * x := by rw [hR, hhx, hxdef]; ring
  set S1 := 24 - 16 * σ + x * (160 * σ - 224) + x ^ 2 * (272 - 192 * σ) with hS1
  have e1 : (h * R + K) ^ 2 - h ^ 2 = x ^ 2 * S1 := by
    rw [hK, hRx, hhx, hS1]
    linear_combination (4 * x ^ 2 * (9 * σ ^ 2 * x ^ 2 - 24 * σ * x ^ 2 + 12 * σ * x +
      34 * x ^ 2 - 28 * x + 3)) * hσ2
  have e2 : K ^ 2 - (σ - 1) ^ 2 * ((h * R + K) ^ 2 - h ^ 2) =
      -16 * x ^ 3 * ((58 - 41 * σ) + (338 * σ - 478) * x) := by
    rw [hK, hRx, hhx]
    linear_combination (-4 * x ^ 2 * (9 * σ ^ 4 * x ^ 2 - 42 * σ ^ 3 * x ^ 2 + 12 * σ ^ 3 * x +
      10 * σ ^ 2 * x ^ 2 - 52 * σ ^ 2 * x + 3 * σ ^ 2 + 292 * σ * x ^ 2 + 54 * σ * x - 10 * σ -
      828 * x ^ 2 + 52 * x + 8)) * hσ2
  have hS1lo : 24 - 16 * σh + xlo * (160 * σl - 224) + xlo ^ 2 * (272 - 192 * σh) ≤ S1 := by
    rw [hS1]
    have t1 : xlo * (160 * σl - 224) ≤ x * (160 * σ - 224) :=
      mul_le_mul hxl (by linarith) hc0 hx0.le
    have t2 : xlo ^ 2 * (272 - 192 * σh) ≤ x ^ 2 * (272 - 192 * σ) :=
      mul_le_mul (pow_le_pow_left₀ hxl0 hxl 2) (by linarith) hc0' (by positivity)
    linarith
  have hS1pos : 0 < S1 := by
    have : 0 ≤ xlo * (160 * σl - 224) + xlo ^ 2 * (272 - 192 * σh) := by positivity
    linarith
  have hw : (58 - 41 * σ) + (338 * σ - 478) * x ≤ (58 - 41 * σl) + (338 * σh - 478) * xhi := by
    have t1 : (338 * σ - 478) * x ≤ (338 * σh - 478) * x :=
      mul_le_mul_of_nonneg_right (by linarith) hx0.le
    have t2 : (338 * σh - 478) * x ≤ (338 * σh - 478) * xhi :=
      mul_le_mul_of_nonneg_left hxh hc0''
    linarith
  have hfx : 2 * (σl - 1) - β * xhi ≤ 2 * (σ - 1) - β * x := by
    have : β * x ≤ β * xhi := mul_le_mul_of_nonneg_left hxh hβ
    linarith
  -- the key square inequality
  have hsq : ((σ - 1 - β * x) * Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) ^ 2 ≤ K ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by rw [e1]; positivity)]
    have hk : K ^ 2 - (σ - 1 - β * x) ^ 2 * ((h * R + K) ^ 2 - h ^ 2) =
        x ^ 3 * (β * (2 * (σ - 1) - β * x) * S1 -
          16 * ((58 - 41 * σ) + (338 * σ - 478) * x)) := by
      have := e2; rw [e1] at this ⊢; linear_combination this
    have hpos : 0 ≤ β * (2 * (σ - 1) - β * x) * S1 -
        16 * ((58 - 41 * σ) + (338 * σ - 478) * x) := by
      have m1 : β * (2 * (σl - 1) - β * xhi) ≤ β * (2 * (σ - 1) - β * x) :=
        mul_le_mul_of_nonneg_left hfx hβ
      have m2 : β * (2 * (σl - 1) - β * xhi) *
          (24 - 16 * σh + xlo * (160 * σl - 224) + xlo ^ 2 * (272 - 192 * σh)) ≤
          β * (2 * (σ - 1) - β * x) * S1 :=
        mul_le_mul m1 hS1lo (by
          have := mul_nonneg hxl0 hc0; have := mul_nonneg (pow_nonneg hxl0 2) hc0'; linarith)
          (mul_nonneg hβ (hc1.trans hfx))
      linarith
    have : 0 ≤ x ^ 3 * (β * (2 * (σ - 1) - β * x) * S1 -
        16 * ((58 - 41 * σ) + (338 * σ - 478) * x)) := mul_nonneg (by positivity) hpos
    linarith
  have hs : 0 < Real.sqrt ((h * R + K) ^ 2 - h ^ 2) := by
    apply Real.sqrt_pos.2; rw [e1]; positivity
  have hK0 : 0 ≤ K := by
    rw [hK, hRx]
    have : 0 ≤ (6 * σ - 8) * x := by apply mul_nonneg <;> linarith
    nlinarith
  have hKs : σ - 1 - β * x ≤ K / Real.sqrt ((h * R + K) ^ 2 - h ^ 2) := by
    rw [le_div_iff₀ hs]
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hK0 two_ne_zero
    linarith
  have hh0 : 0 < h := by rw [hhx]; positivity
  have lhs : Real.pi / h - K * Real.pi / (h * Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) =
      (n / (4 - 2 * σ)) * (1 - K / Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) := by
    rw [hpix, hhx]; field_simp
  have rhs : (n : ℝ) / 2 + Real.pi * β / (4 - 2 * σ) =
      (n / (4 - 2 * σ)) * (2 - σ + β * x) := by
    rw [hpix]; field_simp; ring
  rw [lhs, rhs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith


/-- The allowance `potA h R K` is antitone on `[0, Real.pi]`: for `s` and `t` with `hs : 0 ≤ s`, `hst : s ≤ t` and `ht : t ≤ Real.pi`, the conclusion is `potA h R K t ≤ potA h R K s`. It uses `hK : 0 < K` and `hR : 1 < R`, the latter keeping `R - Real.cos s` and `R - Real.cos t` positive; `Real.cos` is nonincreasing on `[0, Real.pi]`, so `R - Real.cos s ≤ R - Real.cos t` and the fraction `K / (R - Real.cos ·)` falls. The hypothesis `hh` on `h` is not present, since the common additive term `h` does not affect the comparison. -/
theorem cl_A_anti {h R K : ℝ} (hK : 0 < K) (hR : 1 < R) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ Real.pi) : potA h R K t ≤ potA h R K s := by
  unfold potA
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hs ht hst
  have h1 : 0 < R - Real.cos s := by linarith [Real.cos_le_one s]
  have h2 : R - Real.cos s ≤ R - Real.cos t := by linarith
  have := div_le_div_of_nonneg_left hK.le h1 h2
  linarith

/-- The half-angle identity `Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2` for every real `t`, from `Real.cos_two_mul` applied at `t / 2` together with `Real.sin_sq_add_cos_sq`. It rewrites the cosine in terms of the sine at half the angle, as used in the half-angle estimates below. -/
theorem cl_cos_eq (t : ℝ) : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (t / 2)
  have h2 := Real.sin_sq_add_cos_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h1
  linarith

/-- A cubic lower bound for the half-angle sine: for `ht : 0 ≤ t` and any `Y` with `hY : t ^ 2 ≤ Y`, the conclusion is `t / 2 * (1 - Y / 24) ≤ Real.sin (t / 2)`. The bound replaces `t ^ 2` by the larger `Y`, so a larger admissible `Y` gives a weaker right-hand correction factor `1 - Y / 24`; no upper bound on `Y` is assumed. -/
theorem cl_sin_half_ge {t Y : ℝ} (ht : 0 ≤ t) (hY : t ^ 2 ≤ Y) :
    t / 2 * (1 - Y / 24) ≤ Real.sin (t / 2) := by
  have hs := Real.sin_ge_sub_cube (x := t / 2) (by linarith)
  have : t / 2 * (t ^ 2 / 24) ≤ t / 2 * (Y / 24) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- A quadratic lower bound for `1 - Real.cos t`: for `ht : 0 ≤ t`, `hY : t ^ 2 ≤ Y` and `hY24 : Y ≤ 24`, the conclusion is `t ^ 2 / 2 * (1 - Y / 24) ^ 2 ≤ 1 - Real.cos t`. It squares `cl_sin_half_ge` via `cl_cos_eq`; `hY24` keeps the factor `1 - Y / 24` nonnegative, which is what makes the squaring preserve the inequality. -/
theorem cl_one_sub_cos_ge {t Y : ℝ} (ht : 0 ≤ t) (hY : t ^ 2 ≤ Y) (hY24 : Y ≤ 24) :
    t ^ 2 / 2 * (1 - Y / 24) ^ 2 ≤ 1 - Real.cos t := by
  have h1 := cl_sin_half_ge ht hY
  have h0 : 0 ≤ t / 2 * (1 - Y / 24) := mul_nonneg (by linarith) (by linarith)
  have h2 := pow_le_pow_left₀ h0 h1 2
  rw [cl_cos_eq t]
  nlinarith

/-- The half-angle sine is monotone from the left endpoint `y` into the symmetric interval `[y, 2 * Real.pi - y]`: given `hy : 0 < y`, `hyπ : y ≤ Real.pi`, `h1 : y ≤ ψ` and `h2 : ψ ≤ 2 * Real.pi - y`, the conclusion is `Real.sin (y / 2) ≤ Real.sin (ψ / 2)`. The half angles lie in `[0, Real.pi]`, symmetric about `Real.pi / 2`, so the sine rises up to `Real.pi / 2` and then falls back, never below its value at `y / 2`. -/
theorem cl_sin_half_mono {y ψ : ℝ} (hy : 0 < y) (hyπ : y ≤ Real.pi) (h1 : y ≤ ψ)
    (h2 : ψ ≤ 2 * Real.pi - y) : Real.sin (y / 2) ≤ Real.sin (ψ / 2) := by
  rcases le_total (ψ / 2) (Real.pi / 2) with hle | hle
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle (by linarith)
  · rw [← Real.sin_pi_sub (ψ / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

/-- The derivative of the allowance at `ψ`: given only `hR : 1 < R`, the derivative of `potA h R K` at `ψ` is `-(K * Real.sin ψ) / (R - Real.cos ψ) ^ 2`. The hypothesis keeps `R - Real.cos ψ` nonzero, since `Real.cos ψ ≤ 1`; the constant term `h` and the constant numerator `K` contribute no derivative of their own. No sign hypothesis on `h` or `K` is needed. -/
theorem cl_hasDerivAt_A {h R K : ℝ} (hR : 1 < R) (ψ : ℝ) :
    HasDerivAt (potA h R K) (-(K * Real.sin ψ) / (R - Real.cos ψ) ^ 2) ψ := by
  have hd : HasDerivAt (fun t => R - Real.cos t) (Real.sin ψ) ψ := by
    simpa using (Real.hasDerivAt_cos ψ).const_sub R
  have hne : R - Real.cos ψ ≠ 0 := by linarith [Real.cos_le_one ψ]
  have := ((hasDerivAt_const ψ K).div hd hne).const_add h
  unfold potA
  convert this using 1
  ring

/-- The slope bound `K sin ψ ≤ (R - cos ψ)²` on `[y, 2π - y]` from `K ≤ 2 sin³(y/2)`-type data. -/
theorem cl_lip {R K y YH C ψ : ℝ} (hR : 1 < R) (hK : 0 < K) (hy : 0 < y) (hyπ : y ≤ Real.pi)
    (hYH : y ^ 2 ≤ YH) (hC : 0 < C) (hKy : K * C = y ^ 3) (hlip : 4 / C ≤ (1 - YH / 24) ^ 3)
    (h1 : y ≤ ψ) (h2 : ψ ≤ 2 * Real.pi - y) :
    K * Real.sin ψ ≤ (R - Real.cos ψ) ^ 2 := by
  have hYH24 : YH ≤ 24 := by
    by_contra hc
    have : (1 - YH / 24) ^ 3 < 0 := by
      have : 1 - YH / 24 < 0 := by linarith
      exact Odd.pow_neg (by decide) this
    have : 0 < 4 / C := by positivity
    linarith
  set s := Real.sin (ψ / 2)
  set c := Real.cos (ψ / 2)
  set s0 := y / 2 * (1 - YH / 24)
  have hs0 : 0 ≤ s0 := mul_nonneg (by linarith) (by linarith)
  have hss0 : s0 ≤ s := (cl_sin_half_ge hy.le hYH).trans (cl_sin_half_mono hy hyπ h1 h2)
  have hsin : Real.sin ψ = 2 * s * c := by
    rw [← Real.sin_two_mul]; ring_nf
  have hcos : Real.cos ψ = 1 - 2 * s ^ 2 := cl_cos_eq ψ
  have hc1 : c ≤ 1 := Real.cos_le_one _
  -- K ≤ 2 s0^3
  have hK2 : K ≤ 2 * s0 ^ 3 := by
    have e : 2 * s0 ^ 3 = y ^ 3 / 4 * (1 - YH / 24) ^ 3 := by ring
    rw [e]
    have hKe : K = y ^ 3 / C := by field_simp; linarith
    rw [hKe, div_le_iff₀ hC]
    have : y ^ 3 * (4 / C) ≤ y ^ 3 * (1 - YH / 24) ^ 3 :=
      mul_le_mul_of_nonneg_left hlip (by positivity)
    have e2 : y ^ 3 * (4 / C) = 4 * y ^ 3 / C := by ring
    rw [e2, div_le_iff₀ hC] at this
    nlinarith
  have hs03 : s0 ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hs0 hss0 3
  have hspos : 0 ≤ s := hs0.trans hss0
  rw [hsin, hcos]
  have hKs : 2 * K * s * c ≤ 2 * K * s := by
    have : 0 ≤ 2 * K * s := by positivity
    nlinarith
  have h4 : 2 * K * s ≤ 4 * s ^ 4 := by nlinarith
  have h5 : 4 * s ^ 4 ≤ (R - (1 - 2 * s ^ 2)) ^ 2 := by nlinarith [sq_nonneg s]
  nlinarith

/-- The greedy-step function `ψ ↦ ψ + potA h R K ψ` is monotone on `Set.Icc y (2 * Real.pi - y)`, given `hR : 1 < R` and the slope bound `hL`, which states `K * Real.sin ψ ≤ (R - Real.cos ψ) ^ 2` for every `ψ` with `y ≤ ψ` and `ψ ≤ 2 * Real.pi - y`. The derivative of `ψ + potA h R K ψ` is `1 - (K * Real.sin ψ) / (R - Real.cos ψ) ^ 2` by `cl_hasDerivAt_A`, and `hL` makes it nonnegative. The hypothesis `_hK : 0 < K` is named with an underscore because the monotonicity argument uses only `hL`. -/
theorem cl_mono_g {h R K y : ℝ} (hR : 1 < R) (_hK : 0 < K)
    (hL : ∀ ψ, y ≤ ψ → ψ ≤ 2 * Real.pi - y → K * Real.sin ψ ≤ (R - Real.cos ψ) ^ 2) :
    MonotoneOn (fun ψ => ψ + potA h R K ψ) (Set.Icc y (2 * Real.pi - y)) := by
  have hd : ∀ ψ, HasDerivAt (fun ψ => ψ + potA h R K ψ)
      (1 + -(K * Real.sin ψ) / (R - Real.cos ψ) ^ 2) ψ :=
    fun ψ => (hasDerivAt_id ψ).add (cl_hasDerivAt_A hR ψ)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact (continuous_id.add (cl_A_cont hR)).continuousOn
  · exact fun ψ _ => (hd ψ).differentiableAt.differentiableWithinAt
  · intro ψ hψ
    rw [interior_Icc] at hψ
    rw [(hd ψ).deriv]
    have hpos : 0 < (R - Real.cos ψ) ^ 2 := by
      have : 0 < R - Real.cos ψ := by linarith [Real.cos_le_one ψ]
      positivity
    have := hL ψ hψ.1.le hψ.2.le
    have : K * Real.sin ψ / (R - Real.cos ψ) ^ 2 ≤ 1 := (div_le_one hpos).2 this
    rw [neg_div]
    linarith

/-- The potential `potPhi h R K ψ = (∫ t in (0 : ℝ)..ψ, 1 / potA h R K t) + Real.log (potA h R K ψ) / 2` is monotone on `Set.Icc y Real.pi`, given `hh : 0 < h`, `hR : 1 < R`, `hK : 0 < K` and the slope bound `hL`, which states `K * Real.sin ψ ≤ (R - Real.cos ψ) ^ 2` for every `ψ` with `y ≤ ψ` and `ψ ≤ Real.pi`. The derivative of `potPhi h R K` is `1 / potA h R K ψ` plus half the derivative of `Real.log (potA h R K ·)`, given by `cl_hasDerivAt_A`; using `cl_A_pos` it equals `(2 - K * Real.sin ψ / (R - Real.cos ψ) ^ 2) / (2 * potA h R K ψ)`, nonnegative by `hL`. -/
theorem cl_mono_phi {h R K y : ℝ} (hh : 0 < h) (hR : 1 < R) (hK : 0 < K)
    (hL : ∀ ψ, y ≤ ψ → ψ ≤ Real.pi → K * Real.sin ψ ≤ (R - Real.cos ψ) ^ 2) :
    MonotoneOn (potPhi h R K) (Set.Icc y Real.pi) := by
  have hd : ∀ ψ, HasDerivAt (potPhi h R K)
      (1 / potA h R K ψ + (-(K * Real.sin ψ) / (R - Real.cos ψ) ^ 2 / potA h R K ψ) / 2) ψ := by
    intro ψ
    have h1 := ((cl_inv_cont hh hK hR).integral_hasStrictDerivAt 0 ψ).hasDerivAt
    have h2 := ((cl_hasDerivAt_A (h := h) (K := K) hR ψ).log (cl_A_pos hh hK hR ψ).ne').div_const 2
    exact h1.add h2
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun ψ _ => (hd ψ).continuousAt.continuousWithinAt
  · exact fun ψ _ => (hd ψ).differentiableAt.differentiableWithinAt
  · intro ψ hψ
    rw [interior_Icc] at hψ
    rw [(hd ψ).deriv]
    have hA := cl_A_pos hh hK hR ψ
    have hpos : 0 < (R - Real.cos ψ) ^ 2 := by
      have : 0 < R - Real.cos ψ := by linarith [Real.cos_le_one ψ]
      positivity
    have := hL ψ hψ.1.le hψ.2.le
    have h3 : K * Real.sin ψ / (R - Real.cos ψ) ^ 2 ≤ 1 := (div_le_one hpos).2 this
    have e : 1 / potA h R K ψ + (-(K * Real.sin ψ) / (R - Real.cos ψ) ^ 2 / potA h R K ψ) / 2 =
        (2 - K * Real.sin ψ / (R - Real.cos ψ) ^ 2) / (2 * potA h R K ψ) := by
      field_simp; ring
    rw [e]
    apply div_nonneg (by linarith) (by positivity)

/-- Left Riemann sums bound `∫₀^y 1/potA` from below (`1/potA` increases on `[0, π]`). -/
theorem cl_riemann {h R K y : ℝ} (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) (hy : 0 ≤ y)
    (hyπ : y ≤ Real.pi) (M : ℕ) (hM : 0 < M) :
    (∑ j ∈ Finset.range M, y / M * (1 / potA h R K (j * y / M))) ≤
      ∫ t in (0 : ℝ)..y, 1 / potA h R K t := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set a : ℕ → ℝ := fun k => k * y / M with ha
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := M)
    (μ := MeasureTheory.volume) (f := fun t => 1 / potA h R K t)
    (fun k _ => cl_ii hh hK hR _ _)
  have a0 : a 0 = 0 := by simp [ha]
  have aM : a M = y := by simp only [ha]; field_simp
  rw [a0, aM] at hsum
  rw [← hsum]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : (k : ℝ) + 1 ≤ M := by
    have := Finset.mem_range.1 hk; exact_mod_cast this
  have hak : 0 ≤ a k := by simp only [ha]; positivity
  have hak1 : a k ≤ a (k + 1) := by
    simp only [ha]; push_cast
    apply div_le_div_of_nonneg_right _ hM0.le; nlinarith
  have hak2 : a (k + 1) ≤ y := by
    simp only [ha]; push_cast
    rw [div_le_iff₀ hM0]; nlinarith
  have hmono : ∀ t ∈ Set.Icc (a k) (a (k + 1)), 1 / potA h R K (a k) ≤ 1 / potA h R K t := by
    intro t ht
    apply one_div_le_one_div_of_le (cl_A_pos hh hK hR t)
    exact cl_A_anti hK hR hak ht.1 (by linarith [ht.2])
  have := intervalIntegral.integral_mono_on hak1 intervalIntegrable_const (cl_ii hh hK hR _ _) hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  have e : a (k + 1) - a k = y / M := by simp only [ha]; push_cast; field_simp; ring
  rw [e] at this
  exact this

theorem cl_phi_sub {h R K : ℝ} (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) (y z : ℝ) :
    potPhi h R K z - potPhi h R K y = (∫ t in y..z, 1 / potA h R K t) +
      (Real.log (potA h R K z) - Real.log (potA h R K y)) / 2 := by
  unfold potPhi
  have := intervalIntegral.integral_interval_sub_left (cl_ii hh hK hR 0 z) (cl_ii hh hK hR 0 y)
  linarith


theorem cl_odd_r {h R K : ℝ} (hh : 0 < h) (hK : 0 < K) (hR : 1 < R) (hK8 : K ≤ 1 / 8)
    (hP : potA h R K Real.pi ≤ 1 / 2) :
    potA h R K (Real.pi - potA h R K Real.pi / 2) - potA h R K Real.pi ≤
      potA h R K Real.pi / 256 := by
  have hPpos := cl_A_pos hh hK hR Real.pi
  generalize hPd : potA h R K Real.pi = P at hP hPpos ⊢
  have hPeq : P = h + K / (R + 1) := by
    rw [← hPd]; unfold potA; rw [Real.cos_pi, sub_neg_eq_add]
  have hW : potA h R K (Real.pi - P / 2) = h + K / (R + Real.cos (P / 2)) := by
    unfold potA; rw [Real.cos_pi_sub, sub_neg_eq_add]
  rw [hW]
  have hcu : 1 - (P / 2) ^ 2 / 2 ≤ Real.cos (P / 2) := Real.one_sub_sq_div_two_le_cos
  have hcu1 : Real.cos (P / 2) ≤ 1 := Real.cos_le_one _
  generalize Real.cos (P / 2) = c at hcu hcu1 ⊢
  have hD1 : 1 ≤ R + c := by nlinarith
  have hD2 : 0 < R + 1 := by linarith
  have e : h + K / (R + c) - P = K * (1 - c) / ((R + c) * (R + 1)) := by
    rw [hPeq]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : K * (1 - c) ≤ K * (P ^ 2 / 8) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hK.le
  have h2 : 2 ≤ (R + c) * (R + 1) := by nlinarith
  have h3 : K * (P ^ 2 / 8) ≤ P / 128 := by
    have : P ^ 2 ≤ P / 2 := by nlinarith
    nlinarith
  nlinarith

theorem cl_YH24 {C YH : ℝ} (hC : 0 < C) (hlip : 4 / C ≤ (1 - YH / 24) ^ 3) :
    0 < 1 - YH / 24 := by
  by_contra hc
  push Not at hc
  have : (1 - YH / 24) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hc
  have : 0 < 4 / C := by positivity
  linarith

/-- **Core assembly** from scaled data at `y`: valley, steps and count. -/
theorem cl_valley {h R K y C HL DH : ℝ} (hK0 : 0 < K) (_hR1 : 1 < R) (hy : 0 < y)
    (hKe : K = y ^ 3 / C) (hHL : HL * y ≤ h) (hDH : R - 1 ≤ DH * y ^ 2) (helse : y ≤ h + R)
    (hval : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → (1 - v - HL) * (DH + v ^ 2 / 2) ≤ 1 / C) :
    ∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y → y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
      else R - Real.sqrt (2 - 2 * Real.cos ψ)) := by
  intro ψ hψ0 hψy
  split_ifs with hreg'
  · have hden : 0 < R - Real.cos ψ := by linarith [Real.cos_le_one ψ]
    by_cases hc : y - ψ - h ≤ 0
    · have : 0 ≤ K / (R - Real.cos ψ) := by positivity
      linarith
    push Not at hc
    have hcos : R - Real.cos ψ ≤ (R - 1) + ψ ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := ψ)]
    obtain ⟨v, hv0, hv1, hψv⟩ : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ ψ = v * y :=
      ⟨ψ / y, div_nonneg hψ0 hy.le, (div_le_one hy).2 hψy, by field_simp⟩
    have key := hval v hv0 hv1
    have hp1 : y - ψ - h ≤ y * (1 - v - HL) := by
      have e : y * (1 - v - HL) = y - v * y - HL * y := by ring
      rw [e, hψv]; linarith
    have hq1 : R - 1 + ψ ^ 2 / 2 ≤ y ^ 2 * (DH + v ^ 2 / 2) := by
      have e : y ^ 2 * (DH + v ^ 2 / 2) = DH * y ^ 2 + (v * y) ^ 2 / 2 := by ring
      rw [e, hψv]; linarith
    have hprod : (y - ψ - h) * (R - Real.cos ψ) ≤
        (y * (1 - v - HL)) * (y ^ 2 * (DH + v ^ 2 / 2)) :=
      mul_le_mul hp1 (hcos.trans hq1) hden.le (by linarith)
    have e3 : (y * (1 - v - HL)) * (y ^ 2 * (DH + v ^ 2 / 2)) =
        y ^ 3 * ((1 - v - HL) * (DH + v ^ 2 / 2)) := by ring
    have h4 : y ^ 3 * ((1 - v - HL) * (DH + v ^ 2 / 2)) ≤ y ^ 3 * (1 / C) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    have e4 : y ^ 3 * (1 / C) = K := by rw [hKe]; ring
    have hfin : y - ψ - h ≤ K / (R - Real.cos ψ) := by
      rw [le_div_iff₀ hden]; linarith
    linarith
  · have h2 : 2 - 2 * Real.cos ψ ≤ ψ ^ 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := ψ)]
    have : Real.sqrt (2 - 2 * Real.cos ψ) ≤ ψ := by
      calc Real.sqrt (2 - 2 * Real.cos ψ) ≤ Real.sqrt (ψ ^ 2) := Real.sqrt_le_sqrt h2
        _ = ψ := Real.sqrt_sq hψ0
    linarith
theorem cl_S {h R K y C HY DL YH : ℝ} (M : ℕ) (T : ℕ → ℝ) (hh0 : 0 < h) (hK0 : 0 < K)
    (hR1 : 1 < R) (hy : 0 < y) (hyπ : y ≤ Real.pi) (hC : 0 < C) (hKe : K = y ^ 3 / C)
    (hHY : h ≤ HY * y) (hHY0 : 0 ≤ HY) (hDL : DL * y ^ 2 ≤ R - 1) (hDL0 : 0 ≤ DL)
    (hYH : y ^ 2 ≤ YH) (hYH24 : YH ≤ 24) (hM : 0 < M) (hT0 : T 0 ≤ 0)
    (hT : ∀ j : ℕ, 1 ≤ j → j < M → T j ≤ 1 / ((M : ℝ) * (HY + 1 / C /
      (DL + (j : ℝ) ^ 2 / (2 * (M : ℝ) ^ 2) * (1 - YH * (j : ℝ) ^ 2 / (24 * (M : ℝ) ^ 2)) ^ 2)))) :
    (∑ j ∈ Finset.range M, T j) ≤ ∫ t in (0 : ℝ)..y, 1 / potA h R K t := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine le_trans ?_ (cl_riemann hh0 hK0 hR1 hy.le hyπ M hM)
  apply Finset.sum_le_sum
  intro j hj
  have hjM := Finset.mem_range.1 hj
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have := cl_A_pos hh0 hK0 hR1 (((0 : ℕ) : ℝ) * y / M)
    have : 0 ≤ y / M * (1 / potA h R K (((0 : ℕ) : ℝ) * y / M)) := by positivity
    linarith
  · refine (hT j hj1 hjM).trans ?_
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjM' : (j : ℝ) < M := by exact_mod_cast hjM
    have ht0 : 0 ≤ (j : ℝ) * y / M := by positivity
    have hjj : (j : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hjM'.le 2
    have ht2 : ((j : ℝ) * y / M) ^ 2 ≤ YH * (j : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
      rw [div_pow, mul_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hYH (sq_nonneg _)
    have hYH0' : 0 ≤ YH := (sq_nonneg y).trans hYH
    have hYt : YH * (j : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ 24 := by
      rw [div_le_iff₀ (by positivity)]
      calc YH * (j : ℝ) ^ 2 ≤ YH * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hjj hYH0'
        _ ≤ 24 * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hYH24 (sq_nonneg _)
    have hcos := cl_one_sub_cos_ge ht0 ht2 hYt
    have hYH0 : 0 < YH := (pow_pos hy 2).trans_le hYH
    have hlt : 0 < 1 - YH * (j : ℝ) ^ 2 / (24 * (M : ℝ) ^ 2) := by
      have : YH * (j : ℝ) ^ 2 < 24 * (M : ℝ) ^ 2 := by
        have hjj' : (j : ℝ) ^ 2 < (M : ℝ) ^ 2 := pow_lt_pow_left₀ hjM' (by linarith) two_ne_zero
        calc YH * (j : ℝ) ^ 2 ≤ 24 * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hYH24 (sq_nonneg _)
          _ < 24 * (M : ℝ) ^ 2 := by linarith
      rw [sub_pos, div_lt_one (by positivity)]; exact this
    set qj := (j : ℝ) ^ 2 / (2 * (M : ℝ) ^ 2) * (1 - YH * (j : ℝ) ^ 2 / (24 * (M : ℝ) ^ 2)) ^ 2
      with hqjdef
    have hqj : y ^ 2 * qj = ((j : ℝ) * y / M) ^ 2 / 2 *
        (1 - YH * (j : ℝ) ^ 2 / (M : ℝ) ^ 2 / 24) ^ 2 := by
      rw [hqjdef]; field_simp
    have hqpos : 0 < qj := by rw [hqjdef]; positivity
    have hden : y ^ 2 * (DL + qj) ≤ R - Real.cos ((j : ℝ) * y / M) := by
      have e : y ^ 2 * (DL + qj) = DL * y ^ 2 + y ^ 2 * qj := by ring
      rw [e, hqj]; linarith
    have hp : 0 < y ^ 2 * (DL + qj) := by positivity
    have hB : potA h R K ((j : ℝ) * y / M) ≤ y * (HY + 1 / C / (DL + qj)) := by
      unfold potA
      have := div_le_div_of_nonneg_left hK0.le hp hden
      have e : K / (y ^ 2 * (DL + qj)) = y * (1 / C / (DL + qj)) := by
        rw [hKe]; field_simp
      have e2 : y * (HY + 1 / C / (DL + qj)) = HY * y + y * (1 / C / (DL + qj)) := by ring
      linarith
    have hBpos : 0 < HY + 1 / C / (DL + qj) := by positivity
    have hA := cl_A_pos hh0 hK0 hR1 ((j : ℝ) * y / M)
    rw [show y / M * (1 / potA h R K ((j : ℝ) * y / M)) =
      y / (M * potA h R K ((j : ℝ) * y / M)) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hB hM0.le
    nlinarith
theorem cl_phipi {h R K y C HY HL DH YH Ub S : ℝ} (n : ℕ) (hh0 : 0 < h) (hK0 : 0 < K)
    (hR1 : 1 < R) (hy : 0 < y) (hC : 0 < C) (hKe : K = y ^ 3 / C) (hHY : h ≤ HY * y)
    (hHL : HL * y ≤ h) (hDH : R - 1 ≤ DH * y ^ 2) (hYH : y ^ 2 ≤ YH) (hHL0 : 0 ≤ HL)
    (hDH0 : 0 ≤ DH)
    (hU : Real.pi / h - K * Real.pi / (h * Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) ≤
      (n : ℝ) / 2 + Ub - 1)
    (hS : S ≤ ∫ t in (0 : ℝ)..y, 1 / potA h R K t)
    (hE : Ub + 1 / 100 ≤ S + 1 / 2 - (HY + YH / (2 * C)) / (HL + 1 / C / (DH + 1 / 2)) / 2) :
    potPhi h R K Real.pi - potPhi h R K y ≤ (n : ℝ) / 2 - 1 - 1 / 100 := by
  rw [cl_phi_sub hh0 hK0 hR1]
  have hsplit := intervalIntegral.integral_interval_sub_left (cl_ii hh0 hK0 hR1 0 Real.pi)
    (cl_ii hh0 hK0 hR1 0 y)
  rw [← hsplit, cl_int_pi hh0 hK0 hR1]
  have hApi_up : potA h R K Real.pi ≤ y * (HY + YH / (2 * C)) := by
    unfold potA
    rw [Real.cos_pi, sub_neg_eq_add]
    have h1 : K / (R + 1) ≤ K / 2 := div_le_div_of_nonneg_left hK0.le (by norm_num) (by linarith)
    have h2 : K / 2 ≤ y * (YH / (2 * C)) := by
      rw [hKe]
      have e : y ^ 3 / C / 2 = y * (y ^ 2 / (2 * C)) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hy.le
      exact div_le_div_of_nonneg_right hYH (by positivity)
    have e2 : y * (HY + YH / (2 * C)) = HY * y + y * (YH / (2 * C)) := by ring
    linarith
  have hAy_lo : y * (HL + 1 / C / (DH + 1 / 2)) ≤ potA h R K y := by
    unfold potA
    have hden : R - Real.cos y ≤ y ^ 2 * (DH + 1 / 2) := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := y)]
    have hpos : 0 < R - Real.cos y := by linarith [Real.cos_le_one y]
    have := div_le_div_of_nonneg_left hK0.le hpos hden
    have e : K / (y ^ 2 * (DH + 1 / 2)) = y * (1 / C / (DH + 1 / 2)) := by
      rw [hKe]; field_simp
    have e2 : y * (HL + 1 / C / (DH + 1 / 2)) = HL * y + y * (1 / C / (DH + 1 / 2)) := by ring
    linarith
  have hA0 := cl_A_pos hh0 hK0 hR1 y
  have hApos := cl_A_pos hh0 hK0 hR1 Real.pi
  have hBpos : 0 < HL + 1 / C / (DH + 1 / 2) := by positivity
  have hlog : Real.log (potA h R K Real.pi) - Real.log (potA h R K y) ≤
      (HY + YH / (2 * C)) / (HL + 1 / C / (DH + 1 / 2)) - 1 := by
    rw [← Real.log_div hApos.ne' hA0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hApos hA0)).trans ?_
    have : potA h R K Real.pi / potA h R K y ≤
        (y * (HY + YH / (2 * C))) / (y * (HL + 1 / C / (DH + 1 / 2))) :=
      div_le_div₀ (hApos.le.trans hApi_up) hApi_up (by positivity) hAy_lo
    rw [mul_div_mul_left _ _ hy.ne'] at this
    linarith
  linarith
theorem cl_odd {h R K y : ℝ} (n : ℕ) (hh0 : 0 < h) (hK0 : 0 < K) (hR1 : 1 < R) (hy0 : 0 ≤ y)
    (hK8 : K ≤ 1 / 8) (hApi : h + K / 2 ≤ 1 / 2)
    (hphi : MonotoneOn (potPhi h R K) (Set.Icc y Real.pi))
    (hPhiPi : potPhi h R K Real.pi - potPhi h R K y ≤ (n : ℝ) / 2 - 1 - 1 / 100) :
    ∀ z : ℝ, y ≤ z → z < Real.pi →
        potPhi h R K y + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z := by
  intro z hz1 hz2 hz
  by_contra hlt
  push Not at hlt
  have hP := cl_A_pos hh0 hK0 hR1 Real.pi
  have hPle : potA h R K Real.pi ≤ 1 / 2 := by
    unfold potA; rw [Real.cos_pi, sub_neg_eq_add]
    have : K / (R + 1) ≤ K / 2 := div_le_div_of_nonneg_left hK0.le (by norm_num) (by linarith)
    linarith
  have hr := cl_odd_r hh0 hK0 hR1 hK8 hPle
  have hAz : potA h R K Real.pi ≤ potA h R K z :=
    cl_A_anti hK0 hR1 (by linarith) hz2.le le_rfl
  generalize hPd : potA h R K Real.pi = P at hP hPle hr hAz
  generalize hwd : Real.pi - P / 2 = w at hr
  have hzw : z ≤ w := by rw [← hwd]; linarith
  have hw1 : y ≤ w := hz1.trans hzw
  have hwπ : w ≤ Real.pi := by rw [← hwd]; linarith
  have hw0 : 0 ≤ w := by linarith
  have h1 := hphi ⟨hz1, hz2.le⟩ ⟨hw1, hwπ⟩ hzw
  have hW := cl_A_pos hh0 hK0 hR1 w
  have hPW : P ≤ potA h R K w := by rw [← hPd]; exact cl_A_anti hK0 hR1 hw0 hwπ le_rfl
  generalize hWd : potA h R K w = W at hW hPW hr
  have hint : P / 2 / W ≤ ∫ t in w..Real.pi, 1 / potA h R K t := by
    have hmono : ∀ t ∈ Set.Icc w Real.pi, 1 / W ≤ 1 / potA h R K t := fun t ht => by
      rw [← hWd]
      exact one_div_le_one_div_of_le (cl_A_pos hh0 hK0 hR1 t) (cl_A_anti hK0 hR1 hw0 ht.1 ht.2)
    have := intervalIntegral.integral_mono_on hwπ intervalIntegrable_const
      (cl_ii hh0 hK0 hR1 _ _) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : (Real.pi - w) * (1 / W) = P / 2 / W := by rw [← hwd]; ring
    linarith
  have hlog2 : 1 - W / P ≤ Real.log P - Real.log W := by
    have := Real.log_le_sub_one_of_pos (div_pos hW hP)
    rw [Real.log_div hW.ne' hP.ne'] at this
    linarith
  have h2 := cl_phi_sub hh0 hK0 hR1 w Real.pi
  rw [hPd, hWd] at h2
  have hr1 : W / P ≤ 257 / 256 := by rw [div_le_iff₀ hP]; linarith
  have hr2 : 256 / 257 ≤ P / W := by rw [le_div_iff₀ hW]; linarith
  have e : P / 2 / W = P / W / 2 := by ring
  linarith

theorem cl_core (n : ℕ) (hn : 13 ≤ n) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2)
    (y C HY HL DH DL YH Y1H Ub : ℝ) (M : ℕ) (T : ℕ → ℝ)
    (hy : 0 < y) (hC : 0 < C) (hKy : K * C = y ^ 3)
    (hHY : h ≤ HY * y) (hHL : HL * y ≤ h) (hDH : R - 1 ≤ DH * y ^ 2) (hDL : DL * y ^ 2 ≤ R - 1)
    (hYH : y ^ 2 ≤ YH) (hY1H : y ≤ Y1H)
    (hU : Real.pi / h - K * Real.pi / (h * Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) ≤
      (n : ℝ) / 2 + Ub - 1)
    (helse : y ≤ h + R) (hK8 : K ≤ 1 / 8) (hApi : h + K / 2 ≤ 1 / 2)
    (hHL0 : 0 ≤ HL) (hDL0 : 0 ≤ DL) (hDH0 : 0 ≤ DH)
    (hval : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → (1 - v - HL) * (DH + v ^ 2 / 2) ≤ 1 / C)
    (hlip : 4 / C ≤ (1 - YH / 24) ^ 3)
    (hreg : Y1H / C ≤ (1 - YH / 24) ^ 2 / 2)
    (hF4 : Y1H * (1 + HY + 2 / C / (1 - YH / 24) ^ 2) ≤ 3.141592)
    (hM : 0 < M) (hT0 : T 0 ≤ 0)
    (hT : ∀ j : ℕ, 1 ≤ j → j < M → T j ≤ 1 / ((M : ℝ) * (HY + 1 / C /
      (DL + (j : ℝ) ^ 2 / (2 * (M : ℝ) ^ 2) * (1 - YH * (j : ℝ) ^ 2 / (24 * (M : ℝ) ^ 2)) ^ 2))))
    (hE : Ub + 1 / 100 ≤ (∑ j ∈ Finset.range M, T j) + 1 / 2 -
      (HY + YH / (2 * C)) / (HL + 1 / C / (DH + 1 / 2)) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  -- basic facts
  have hσ : (4 : ℝ) / 3 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hσ' : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hn0 : (0 : ℝ) < n := by
    have : (13 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hπ0 := Real.pi_pos
  have hπ := Real.pi_gt_d6
  have hh0 : 0 < h := by
    rw [hh]; apply div_pos _ hn0
    have : 0 < 2 - Real.sqrt 2 := by linarith
    positivity
  have hR1 : 1 < R := by
    have e : R = 1 + (6 * Real.sqrt 2 - 8) * Real.pi / n := by rw [hR, hh]; ring
    have : 0 < (6 * Real.sqrt 2 - 8) * Real.pi / n := by
      apply div_pos _ hn0
      have : 0 < 6 * Real.sqrt 2 - 8 := by linarith
      positivity
    linarith
  have hK0 : 0 < K := by rw [hK]; nlinarith
  have hKe : K = y ^ 3 / C := by field_simp; linarith
  have hq : 0 < 1 - YH / 24 := cl_YH24 hC hlip
  have hYH24 : YH ≤ 24 := by linarith
  have hHY0 : 0 ≤ HY := by
    by_contra hc; push Not at hc
    have : HY * y < 0 := mul_neg_of_neg_of_pos hc hy
    linarith
  have hfac : 0 ≤ 1 + HY + 2 / C / (1 - YH / 24) ^ 2 := by positivity
  have hY1Hπ : Y1H ≤ 3.141592 := by
    have : Y1H * 1 ≤ Y1H * (1 + HY + 2 / C / (1 - YH / 24) ^ 2) :=
      mul_le_mul_of_nonneg_left (by
        have : 0 ≤ 2 / C / (1 - YH / 24) ^ 2 := by positivity
        linarith) (by linarith)
    linarith
  have hyπ' : y < Real.pi := by linarith
  have hyπ : y ≤ Real.pi := hyπ'.le
  -- slope bound, monotonicity
  have hLip : ∀ ψ, y ≤ ψ → ψ ≤ 2 * Real.pi - y → K * Real.sin ψ ≤ (R - Real.cos ψ) ^ 2 :=
    fun ψ h1 h2 => cl_lip hR1 hK0 hy hyπ hYH hC hKy hlip h1 h2
  have hg := cl_mono_g (h := h) hR1 hK0 hLip
  have hphi := cl_mono_phi (y := y) hh0 hR1 hK0 (fun ψ h1 h2 => hLip ψ h1 (by linarith))
  -- regime on [y, 2π - y]
  have hregime : ∀ ψ, y ≤ ψ → ψ ≤ 2 * Real.pi - y → K ≤ R - Real.cos ψ := by
    intro ψ h1 h2
    have hs := (cl_sin_half_ge hy.le hYH).trans (cl_sin_half_mono hy hyπ h1 h2)
    have hs0 : 0 ≤ y / 2 * (1 - YH / 24) := by positivity
    have hsq := pow_le_pow_left₀ hs0 hs 2
    rw [cl_cos_eq ψ]
    have hKq : K ≤ y ^ 2 / 2 * (1 - YH / 24) ^ 2 := by
      have hyC : y / C ≤ (1 - YH / 24) ^ 2 / 2 :=
        (div_le_div_of_nonneg_right hY1H hC.le).trans hreg
      have e : K = y ^ 2 * (y / C) := by rw [hKe]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hyC (sq_nonneg y)
      linarith
    have e2 : y ^ 2 / 2 * (1 - YH / 24) ^ 2 = 2 * (y / 2 * (1 - YH / 24)) ^ 2 := by ring
    linarith
  -- potA at y
  have hAy_up : potA h R K y ≤ y * (HY + 2 / C / (1 - YH / 24) ^ 2) := by
    have h1 := cl_one_sub_cos_ge hy.le hYH hYH24
    have hden : y ^ 2 / 2 * (1 - YH / 24) ^ 2 ≤ R - Real.cos y := by linarith
    have hpos : 0 < y ^ 2 / 2 * (1 - YH / 24) ^ 2 := by positivity
    unfold potA
    have h2 : K / (R - Real.cos y) ≤ K / (y ^ 2 / 2 * (1 - YH / 24) ^ 2) :=
      div_le_div_of_nonneg_left hK0.le hpos hden
    have e : K / (y ^ 2 / 2 * (1 - YH / 24) ^ 2) = y * (2 / C / (1 - YH / 24) ^ 2) := by
      rw [hKe]; field_simp
    have e2 : y * (HY + 2 / C / (1 - YH / 24) ^ 2) = HY * y + y * (2 / C / (1 - YH / 24) ^ 2) := by
      ring
    linarith
  have hyA : y + potA h R K y ≤ 3.141592 := by
    have e : y * (1 + HY + 2 / C / (1 - YH / 24) ^ 2) =
        y + y * (HY + 2 / C / (1 - YH / 24) ^ 2) := by ring
    have := mul_le_mul_of_nonneg_right hY1H hfac
    linarith
  have hvalley := cl_valley hK0 hR1 hy hKe hHL hDH helse hval
  -- greedy steps
  have hsteps : ∀ y' : ℝ, y ≤ y' → y' < Real.pi → ∀ ψ : ℝ, y' ≤ ψ → ψ ≤ y' + potA h R K y' →
      y' + potA h R K y' ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
        else R - Real.sqrt (2 - 2 * Real.cos ψ)) := by
    intro y' h1 h2 ψ h3 h4
    have hA' : potA h R K y' ≤ potA h R K y := cl_A_anti hK0 hR1 hy.le h1 h2.le
    have hψ2 : ψ ≤ 2 * Real.pi - y := by linarith
    split_ifs with hreg2
    swap
    · exact absurd (hregime ψ (by linarith) hψ2) hreg2
    have := hg ⟨h1, by linarith⟩ ⟨by linarith, hψ2⟩ h3
    have e : potA h R K ψ = h + K / (R - Real.cos ψ) := rfl
    simp only at this
    linarith
  have hS := cl_S M T hh0 hK0 hR1 hy hyπ hC hKe hHY hHY0 hDL hDL0 hYH hYH24 hM hT0 hT
  have hPhiPi := cl_phipi n hh0 hK0 hR1 hy hC hKe hHY hHL hDH hYH hHL0 hDH0 hU hS hE
  refine ⟨y, hy, hyπ', hvalley, hsteps, ?_, fun _ => cl_odd n hh0 hK0 hR1 hy.le hK8 hApi hphi hPhiPi⟩
  intro _ z hz1 hz2
  have := hphi ⟨hz1, hz2.le⟩ ⟨hyπ, le_rfl⟩ hz2.le
  linarith


theorem cl_cube {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 3 ≤ v ^ 3) : u ≤ v := by
  by_contra hc
  push Not at hc
  have := pow_lt_pow_left₀ hc hv (by norm_num : (3 : ℕ) ≠ 0)
  linarith


theorem cl_bHY {a b x y C K HY ah bl xhi : ℝ} (ha0 : 0 < a) (hx0 : 0 < x) (_hb0 : 0 < b)
    (hah : a ≤ ah) (hbl : bl ≤ b) (hxh : x ≤ xhi) (hKb : b * x ≤ K) (hy3 : y ^ 3 = C * K)
    (hC : 0 < C) (hHY0 : 0 ≤ HY) (hy : 0 < y) (nHY : ah ^ 3 * xhi ^ 2 ≤ HY ^ 3 * C * bl) :
    a * x ≤ HY * y := by
  apply cl_cube (by positivity)
  have h1 : a ^ 3 * x ^ 2 ≤ ah ^ 3 * xhi ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ ha0.le hah 3) (pow_le_pow_left₀ hx0.le hxh 2) (by positivity)
      (pow_nonneg (ha0.le.trans hah) 3)
  have h2 : HY ^ 3 * C * bl ≤ HY ^ 3 * C * b := mul_le_mul_of_nonneg_left hbl (by positivity)
  have h3 : HY ^ 3 * C * (b * x) ≤ HY ^ 3 * C * K := mul_le_mul_of_nonneg_left hKb (by positivity)
  calc (a * x) ^ 3 = (a ^ 3 * x ^ 2) * x := by ring
    _ ≤ (HY ^ 3 * C * b) * x := mul_le_mul_of_nonneg_right ((h1.trans nHY).trans h2) hx0.le
    _ = HY ^ 3 * C * (b * x) := by ring
    _ ≤ HY ^ 3 * C * K := h3
    _ = (HY * y) ^ 3 := by rw [mul_pow, hy3]; ring

theorem cl_bHL {a b x y C K HL al bh xlo xhi : ℝ} (ha0 : 0 < a) (hx0 : 0 < x) (hb0 : 0 < b)
    (hal : al ≤ a) (hal0 : 0 ≤ al) (hbh : b ≤ bh) (hxl : xlo ≤ x) (hxl0 : 0 ≤ xlo)
    (hxh : x ≤ xhi) (hK : K = b * x + (b * x) ^ 2 / 2) (hy3 : y ^ 3 = C * K)
    (hC : 0 < C) (hHL0 : 0 ≤ HL)
    (nHL : HL ^ 3 * C * bh * (1 + bh * xhi / 2) ≤ al ^ 3 * xlo ^ 2) :
    HL * y ≤ a * x := by
  apply cl_cube (by positivity)
  have hK1 : K ≤ bh * x * (1 + bh * xhi / 2) := by
    rw [hK]
    have e : b * x + (b * x) ^ 2 / 2 = b * x * (1 + b * x / 2) := by ring
    rw [e]
    have hbx : b * x ≤ bh * xhi := mul_le_mul hbh hxh hx0.le (hb0.le.trans hbh)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hbh hx0.le) (by linarith) (by positivity)
      (by have := hb0.le.trans hbh; positivity)
  have h2 : al ^ 3 * xlo ^ 2 ≤ a ^ 3 * x ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hal0 hal 3) (pow_le_pow_left₀ hxl0 hxl 2) (by positivity)
      (by positivity)
  calc (HL * y) ^ 3 = HL ^ 3 * C * K := by rw [mul_pow, hy3]; ring
    _ ≤ HL ^ 3 * C * (bh * x * (1 + bh * xhi / 2)) :=
        mul_le_mul_of_nonneg_left hK1 (by positivity)
    _ = (HL ^ 3 * C * bh * (1 + bh * xhi / 2)) * x := by ring
    _ ≤ (a ^ 3 * x ^ 2) * x := mul_le_mul_of_nonneg_right (nHL.trans h2) hx0.le
    _ = (a * x) ^ 3 := by ring

theorem cl_bDH {d y C K DH dhi : ℝ} (hd0 : 0 < d) (hdh : d ≤ dhi) (hKd : d ≤ K)
    (hy3 : y ^ 3 = C * K) (hDH0 : 0 ≤ DH) (nDH : dhi ≤ DH ^ 3 * C ^ 2) :
    d ≤ DH * y ^ 2 := by
  apply cl_cube (by positivity)
  have h2 : d ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hd0.le hKd 2
  calc d ^ 3 = d * d ^ 2 := by ring
    _ ≤ (DH ^ 3 * C ^ 2) * K ^ 2 :=
        mul_le_mul (hdh.trans nDH) h2 (by positivity) (by positivity)
    _ = (DH * y ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hy3]; ring

theorem cl_bDL {d y C K DL dlo f : ℝ} (hd0 : 0 < d) (hdl : dlo ≤ d) (hK : K ≤ d * f)
    (hK0 : 0 ≤ K) (hy3 : y ^ 3 = C * K) (hDL0 : 0 ≤ DL) (nDL : DL ^ 3 * C ^ 2 * f ^ 2 ≤ dlo) :
    DL * y ^ 2 ≤ d := by
  apply cl_cube hd0.le
  have hK2 : K ^ 2 ≤ (d * f) ^ 2 := pow_le_pow_left₀ hK0 hK 2
  calc (DL * y ^ 2) ^ 3 = DL ^ 3 * C ^ 2 * K ^ 2 := by
        rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hy3]; ring
    _ ≤ DL ^ 3 * C ^ 2 * (d * f) ^ 2 := mul_le_mul_of_nonneg_left hK2 (by positivity)
    _ = (DL ^ 3 * C ^ 2 * f ^ 2) * d ^ 2 := by ring
    _ ≤ d * d ^ 2 := mul_le_mul_of_nonneg_right (nDL.trans hdl) (sq_nonneg d)
    _ = d ^ 3 := by ring

theorem cl_bYH {y C K Kh YH : ℝ} (hK0 : 0 ≤ K) (hKK : K ≤ Kh) (hy3 : y ^ 3 = C * K)
    (_hC : 0 < C) (hYH0 : 0 ≤ YH) (nYH : C ^ 2 * Kh ^ 2 ≤ YH ^ 3) : y ^ 2 ≤ YH := by
  apply cl_cube hYH0
  have := pow_le_pow_left₀ hK0 hKK 2
  calc (y ^ 2) ^ 3 = C ^ 2 * K ^ 2 := by
        rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hy3]; ring
    _ ≤ C ^ 2 * Kh ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg C)
    _ ≤ YH ^ 3 := nYH

/-- One block of `n`: scaled bounds at `y₁ = (C K)^(1/3)` from rational data. -/
theorem cl_block (n : ℕ) (hn : 13 ≤ n) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2)
    (σl σh xlo xhi C HY HL DH DL YH Y1H β : ℝ) (M : ℕ) (T : ℕ → ℝ)
    (hσl : σl ≤ Real.sqrt 2) (hσh : Real.sqrt 2 ≤ σh)
    (hxl : xlo ≤ Real.pi / n) (hxh : Real.pi / n ≤ xhi) (hxl0 : 0 ≤ xlo)
    (hC : 0 < C) (hβ : 0 ≤ β) (hal : 0 < 4 - 2 * σh) (hbl : 0 < 6 * σl - 8)
    (hc0 : 0 ≤ 160 * σl - 224) (hc0' : 0 ≤ 272 - 192 * σh) (hc0'' : 0 ≤ 338 * σh - 478)
    (hc1 : 0 ≤ 2 * (σl - 1) - β * xhi)
    (hc2 : 16 * ((58 - 41 * σl) + (338 * σh - 478) * xhi) ≤
      β * (2 * (σl - 1) - β * xhi) *
        (24 - 16 * σh + xlo * (160 * σl - 224) + xlo ^ 2 * (272 - 192 * σh)))
    (hs0 : 0 < 24 - 16 * σh)
    (nHY : (4 - 2 * σl) ^ 3 * xhi ^ 2 ≤ HY ^ 3 * C * (6 * σl - 8))
    (nHL : HL ^ 3 * C * (6 * σh - 8) * (1 + (6 * σh - 8) * xhi / 2) ≤ (4 - 2 * σh) ^ 3 * xlo ^ 2)
    (nDH : (6 * σh - 8) * xhi ≤ DH ^ 3 * C ^ 2)
    (nDL : DL ^ 3 * C ^ 2 * (1 + (6 * σh - 8) * xhi / 2) ^ 2 ≤ (6 * σl - 8) * xlo)
    (nYH : C ^ 2 * ((6 * σh - 8) * xhi + ((6 * σh - 8) * xhi) ^ 2 / 2) ^ 2 ≤ YH ^ 3)
    (nY1H : C * ((6 * σh - 8) * xhi + ((6 * σh - 8) * xhi) ^ 2 / 2) ≤ Y1H ^ 3)
    (nHL0 : 0 ≤ HL) (nDL0 : 0 ≤ DL) (nDH0 : 0 ≤ DH) (nY1H0 : 0 ≤ Y1H) (nYH0 : 0 ≤ YH)
    (nHY0 : 0 ≤ HY)
    (nelse : Y1H ≤ 1 + (4 - 2 * σh) * xlo)
    (nK8 : (6 * σh - 8) * xhi + ((6 * σh - 8) * xhi) ^ 2 / 2 ≤ 1 / 8)
    (nApi : (4 - 2 * σl) * xhi + ((6 * σh - 8) * xhi + ((6 * σh - 8) * xhi) ^ 2 / 2) / 2 ≤ 1 / 2)
    (hval : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → (1 - v - HL) * (DH + v ^ 2 / 2) ≤ 1 / C)
    (hlip : 4 / C ≤ (1 - YH / 24) ^ 3)
    (hreg : Y1H / C ≤ (1 - YH / 24) ^ 2 / 2)
    (hF4 : Y1H * (1 + HY + 2 / C / (1 - YH / 24) ^ 2) ≤ 3.141592)
    (hM : 0 < M) (hT0 : T 0 ≤ 0)
    (hT : ∀ j : ℕ, 1 ≤ j → j < M → T j ≤ 1 / ((M : ℝ) * (HY + 1 / C /
      (DL + (j : ℝ) ^ 2 / (2 * (M : ℝ) ^ 2) * (1 - YH * (j : ℝ) ^ 2 / (24 * (M : ℝ) ^ 2)) ^ 2))))
    (hE : 3.141593 * β / (4 - 2 * σh) + 1 + 1 / 100 ≤ (∑ j ∈ Finset.range M, T j) + 1 / 2 -
      (HY + YH / (2 * C)) / (HL + 1 / C / (DH + 1 / 2)) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hn1 : 1 ≤ n := by omega
  have hU := cl_U n hn1 h R K β σl σh xlo xhi hh hR hK hσl hσh hxl hxh hxl0 hβ hc0 hc0' hc0''
    hc1 hc2 hs0
  set σ := Real.sqrt 2 with hσdef
  set x := Real.pi / (n : ℝ) with hxdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : 0 < x := div_pos Real.pi_pos hn0
  set a := 4 - 2 * σ with ha
  set b := 6 * σ - 8 with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hhx : h = a * x := by rw [hh, hxdef, ha]; ring
  have hRx : R - 1 = b * x := by rw [hR, hhx, hxdef, ha, hb]; ring
  have hKx : K = b * x + (b * x) ^ 2 / 2 := by
    rw [hK, show R = 1 + b * x by linarith]; ring
  have hh0 : 0 < h := by rw [hhx]; positivity
  have hd0 : 0 < b * x := by positivity
  have hK0 : 0 < K := by rw [hKx]; positivity
  -- bounds on a, b, x
  have hal' : 4 - 2 * σh ≤ a := by rw [ha]; linarith
  have hah' : a ≤ 4 - 2 * σl := by rw [ha]; linarith
  have hbl' : 6 * σl - 8 ≤ b := by rw [hb]; linarith
  have hbh' : b ≤ 6 * σh - 8 := by rw [hb]; linarith
  have hbx_hi : b * x ≤ (6 * σh - 8) * xhi := mul_le_mul hbh' hxh hx0.le (by linarith)
  have hbx_lo : (6 * σl - 8) * xlo ≤ b * x := mul_le_mul hbl' hxl hxl0 hb0.le
  set Kh := (6 * σh - 8) * xhi + ((6 * σh - 8) * xhi) ^ 2 / 2 with hKh
  have hKKh : K ≤ Kh := by
    rw [hKx, hKh]
    have := pow_le_pow_left₀ hd0.le hbx_hi 2
    linarith
  -- y
  have hCK : 0 ≤ C * K := by positivity
  set y := (C * K) ^ ((3 : ℕ) : ℝ)⁻¹ with hydef
  have hy3 : y ^ 3 = C * K := Real.rpow_inv_natCast_pow hCK (by norm_num)
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hKy : K * C = y ^ 3 := by rw [hy3]; ring
  have hKb : b * x ≤ K := by rw [hKx]; have := sq_nonneg (b * x); linarith
  have hHY : h ≤ HY * y := by
    rw [hhx]; exact cl_bHY ha0 hx0 hb0 hah' hbl' hxh hKb hy3 hC nHY0 hy nHY
  have hHL : HL * y ≤ h := by
    rw [hhx]; exact cl_bHL ha0 hx0 hb0 hal' hal.le hbh' hxl hxl0 hxh hKx hy3 hC nHL0 nHL
  have hK1 : K ≤ b * x * (1 + (6 * σh - 8) * xhi / 2) := by
    rw [hKx]
    have e : b * x + (b * x) ^ 2 / 2 = b * x * (1 + b * x / 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hd0.le
  have hDH : R - 1 ≤ DH * y ^ 2 := by
    rw [hRx]; exact cl_bDH hd0 hbx_hi hKb hy3 nDH0 nDH
  have hDL : DL * y ^ 2 ≤ R - 1 := by
    rw [hRx]; exact cl_bDL hd0 hbx_lo hK1 hK0.le hy3 nDL0 nDL
  have hYH : y ^ 2 ≤ YH := cl_bYH hK0.le hKKh hy3 hC nYH0 nYH
  have hY1H : y ≤ Y1H := by
    apply cl_cube nY1H0
    rw [hy3]
    have := mul_le_mul_of_nonneg_left hKKh hC.le
    linarith
  -- U
  have hU' : Real.pi / h - K * Real.pi / (h * Real.sqrt ((h * R + K) ^ 2 - h ^ 2)) ≤
      (n : ℝ) / 2 + (3.141593 * β / (4 - 2 * σh) + 1) - 1 := by
    have : Real.pi * β / (4 - 2 * σ) ≤ 3.141593 * β / (4 - 2 * σh) := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right Real.pi_lt_d6.le hβ) hal
      linarith
    linarith
  have helse : y ≤ h + R := by
    have : (4 - 2 * σh) * xlo ≤ h := by rw [hhx]; exact mul_le_mul hal' hxl hxl0 ha0.le
    linarith
  have hK8 : K ≤ 1 / 8 := hKKh.trans nK8
  have hApi : h + K / 2 ≤ 1 / 2 := by
    have : h ≤ (4 - 2 * σl) * xhi := by
      rw [hhx]; exact mul_le_mul hah' hxh hx0.le (by linarith)
    linarith
  exact cl_core n hn h R K hh hR hK y C HY HL DH DL YH Y1H (3.141593 * β / (4 - 2 * σh) + 1) M T
    hy hC hKy hHY hHL hDH hDL hYH hY1H hU' helse hK8 hApi nHL0 nDL0 nDH0 hval hlip hreg hF4
    hM hT0 hT hE


theorem cl_xlo (n : ℕ) (hi : ℝ) (hn : 13 ≤ n) (h : (n : ℝ) ≤ hi) :
    3.141592 / hi ≤ Real.pi / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact div_le_div₀ Real.pi_pos.le Real.pi_gt_d6.le hn0 h

theorem cl_xhi (n : ℕ) (lo : ℝ) (hlo : 0 < lo) (h : lo ≤ (n : ℝ)) :
    Real.pi / n ≤ 3.141593 / lo :=
  div_le_div₀ (by norm_num) Real.pi_lt_d6.le hlo h

/-- Block 1 of the count: `13 ≤ n ∧ n ≤ 14`. -/
theorem cl_case1 (n : ℕ) (hn : 13 ≤ n) (hb : 13 ≤ n ∧ n ≤ 14) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hσl : (1.414213562 : ℝ) ≤ Real.sqrt 2 := ((Real.lt_sqrt (by norm_num)).2 (by norm_num)).le
  have hσh : Real.sqrt 2 ≤ 1.414213563 := ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  exact cl_block n hn h R K hh hR hK 1.414213562 1.414213563 (3.141592 / 14) (3.141593 / 13) 11.39
    0.257081 0.240082 0.096692 0.090814 1.259837 1.122426 0.196144 24
    (fun j => ([0, 0.034301, 0.035063, 0.036313, 0.038018, 0.040137, 0.042622, 0.045419, 0.048473, 0.051727, 0.055128, 0.058626, 0.062175, 0.065736, 0.069273, 0.072757, 0.076166, 0.07948, 0.082686, 0.085772, 0.088732, 0.091563, 0.094261, 0.096827] : List ℝ).getD j 0)
    hσl hσh (cl_xlo n 14 hn (by exact_mod_cast hb.2)) (cl_xhi n 13 (by norm_num) (by exact_mod_cast hn)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun v h0 h1 => by
      nlinarith [mul_nonneg h0 (sq_nonneg (v - 0)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v - 0)),
        sq_nonneg (v - 0), mul_nonneg h0 (sub_nonneg.2 h1)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj1 hjM => by interval_cases j <;> norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- Block 2 of the count: `15 ≤ n ∧ n ≤ 18`. -/
theorem cl_case2 (n : ℕ) (hn : 13 ≤ n) (hb : 15 ≤ n ∧ n ≤ 18) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hσl : (1.414213562 : ℝ) ≤ Real.sqrt 2 := ((Real.lt_sqrt (by norm_num)).2 (by norm_num)).le
  have hσh : Real.sqrt 2 ≤ 1.414213563 := ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  exact cl_block n hn h R K hh hR hK 1.414213562 1.414213563 (3.141592 / 18) (3.141593 / 15) 11.39
    0.233689 0.203549 0.092188 0.08393 1.139558 1.067502 0.207024 24
    (fun j => ([0, 0.032832, 0.033649, 0.034989, 0.036821, 0.039102, 0.041783, 0.04481, 0.048125, 0.05167, 0.055389, 0.059227, 0.063137, 0.067074, 0.071001, 0.074886, 0.0787, 0.082423, 0.086037, 0.08953, 0.092892, 0.096117, 0.099203, 0.102147] : List ℝ).getD j 0)
    hσl hσh (cl_xlo n 18 hn (by exact_mod_cast hb.2)) (cl_xhi n 15 (by norm_num) (by exact_mod_cast hb.1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun v h0 h1 => by
      nlinarith [mul_nonneg h0 (sq_nonneg (v - 0)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v - 0)),
        sq_nonneg (v - 0), mul_nonneg h0 (sub_nonneg.2 h1)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj1 hjM => by interval_cases j <;> norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- Block 3 of the count: `19 ≤ n ∧ n ≤ 29`. -/
theorem cl_case3 (n : ℕ) (hn : 13 ≤ n) (hb : 19 ≤ n ∧ n ≤ 29) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hσl : (1.414213562 : ℝ) ≤ Real.sqrt 2 := ((Real.lt_sqrt (by norm_num)).2 (by norm_num)).le
  have hσh : Real.sqrt 2 ≤ 1.414213563 := ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  exact cl_block n hn h R K hh hR hK 1.414213562 1.414213563 (3.141592 / 29) (3.141593 / 19) 11.39
    0.199617 0.148616 0.085203 0.072083 0.96679 0.983255 0.223185 24
    (fun j => ([0, 0.029694, 0.030598, 0.032083, 0.034118, 0.03666, 0.03966, 0.043062, 0.046807, 0.050834, 0.055082, 0.059495, 0.064019, 0.068605, 0.073208, 0.07779, 0.08232, 0.086769, 0.091116, 0.095342, 0.099436, 0.103386, 0.107186, 0.110833] : List ℝ).getD j 0)
    hσl hσh (cl_xlo n 29 hn (by exact_mod_cast hb.2)) (cl_xhi n 19 (by norm_num) (by exact_mod_cast hb.1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun v h0 h1 => by
      nlinarith [mul_nonneg h0 (sq_nonneg (v - 0.438)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v - 0.438)),
        sq_nonneg (v - 0.438), mul_nonneg h0 (sub_nonneg.2 h1)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj1 hjM => by interval_cases j <;> norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- Block 4 of the count: `30 ≤ n ∧ n ≤ 86`. -/
theorem cl_case4 (n : ℕ) (hn : 13 ≤ n) (hb : 30 ≤ n ∧ n ≤ 86) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hσl : (1.414213562 : ℝ) ≤ Real.sqrt 2 := ((Real.lt_sqrt (by norm_num)).2 (by norm_num)).le
  have hσh : Real.sqrt 2 ≤ 1.414213563 := ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  exact cl_block n hn h R K hh hR hK 1.414213562 1.414213563 (3.141592 / 86) (3.141593 / 30) 11.39
    0.147216 0.072342 0.07317 0.050651 0.706258 0.840392 0.241903 24
    (fun j => ([0, 0.022504, 0.023547, 0.025264, 0.027628, 0.0306, 0.034132, 0.038171, 0.042659, 0.047535, 0.052736, 0.058202, 0.063873, 0.069693, 0.07561, 0.081576, 0.087548, 0.09349, 0.099368, 0.105155, 0.110827, 0.116367, 0.121759, 0.126991] : List ℝ).getD j 0)
    hσl hσh (cl_xlo n 86 hn (by exact_mod_cast hb.2)) (cl_xhi n 30 (by norm_num) (by exact_mod_cast hb.1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun v h0 h1 => by
      nlinarith [mul_nonneg h0 (sq_nonneg (v - 0.526)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v - 0.526)),
        sq_nonneg (v - 0.526), mul_nonneg h0 (sub_nonneg.2 h1)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj1 hjM => by interval_cases j <;> norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- Block 5 of the count: `87 ≤ n ∧ n ≤ 336`. -/
theorem cl_case5 (n : ℕ) (hn : 13 ≤ n) (hb : 87 ≤ n ∧ n ≤ 336) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hσl : (1.414213562 : ℝ) ≤ Real.sqrt 2 := ((Real.lt_sqrt (by norm_num)).2 (by norm_num)).le
  have hσh : Real.sqrt 2 ≤ 1.414213563 := ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  exact cl_block n hn h R K hh hR hK 1.414213562 1.414213563 (3.141592 / 336) (3.141593 / 87) 11.39
    0.072392 0.029321 0.05131 0.032512 0.343526 0.586111 0.243613 24
    (fun j => ([0, 0.015416, 0.016584, 0.018518, 0.021203, 0.024615, 0.028723, 0.033495, 0.038892, 0.044869, 0.051383, 0.058385, 0.065826, 0.073657, 0.081827, 0.090288, 0.098991, 0.107891, 0.116944, 0.126108, 0.135343, 0.144615, 0.153889, 0.163136] : List ℝ).getD j 0)
    hσl hσh (cl_xlo n 336 hn (by exact_mod_cast hb.2)) (cl_xhi n 87 (by norm_num) (by exact_mod_cast hb.1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun v h0 h1 => by
      nlinarith [mul_nonneg h0 (sq_nonneg (v - 0.589)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v - 0.589)),
        sq_nonneg (v - 0.589), mul_nonneg h0 (sub_nonneg.2 h1)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj1 hjM => by interval_cases j <;> norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- Block 6 of the count: `337 ≤ n`. -/
theorem cl_case6 (n : ℕ) (hn : 13 ≤ n) (hb : 337 ≤ n) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  have hσl : (1.414213562 : ℝ) ≤ Real.sqrt 2 := ((Real.lt_sqrt (by norm_num)).2 (by norm_num)).le
  have hσh : Real.sqrt 2 ≤ 1.414213563 := ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  exact cl_block n hn h R K hh hR hK 1.414213562 1.414213563 0 (3.141593 / 337) 11.39
    0.029352 0 0.032672 0 0.138681 0.372399 0.243859 24
    (fun j => ([0, 0.00041, 0.001644, 0.003696, 0.006557, 0.010218, 0.014665, 0.019882, 0.025851, 0.03255, 0.039955, 0.048042, 0.056784, 0.066151, 0.076114, 0.086641, 0.097699, 0.109257, 0.121279, 0.133733, 0.146585, 0.1598, 0.173345, 0.187188] : List ℝ).getD j 0)
    hσl hσh (div_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) (cl_xhi n 337 (by norm_num) (by exact_mod_cast hb)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun v h0 h1 => by
      nlinarith [mul_nonneg h0 (sq_nonneg (v - 0.632)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (v - 0.632)),
        sq_nonneg (v - 0.632), mul_nonneg h0 (sub_nonneg.2 h1)])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj1 hjM => by interval_cases j <;> norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- **First servant, greedy steps and the count of servants**, n ≥ 13. -/
theorem count_large (n : ℕ) (hn : 13 ≤ n) (h R K : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h)
    (hK : K = (R ^ 2 - 1) / 2) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ y₁ < Real.pi ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ y₁ → y₁ ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (∀ y : ℝ, y₁ ≤ y → y < Real.pi → ∀ ψ : ℝ, y ≤ ψ → ψ ≤ y + potA h R K y →
        y + potA h R K y ≤ ψ + (h + if K ≤ R - Real.cos ψ then K / (R - Real.cos ψ)
          else R - Real.sqrt (2 - 2 * Real.cos ψ))) ∧
      (Even n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K z < potPhi h R K y₁ + ((n : ℝ) / 2 - 1)) ∧
      (Odd n → ∀ z : ℝ, y₁ ≤ z → z < Real.pi →
        potPhi h R K y₁ + (((n : ℝ) - 1) / 2 - 1) ≤ potPhi h R K z →
          2 * Real.pi ≤ 2 * z + potA h R K z) := by
  rcases (show (13 ≤ n ∧ n ≤ 14) ∨ (15 ≤ n ∧ n ≤ 18) ∨ (19 ≤ n ∧ n ≤ 29) ∨ (30 ≤ n ∧ n ≤ 86) ∨ (87 ≤ n ∧ n ≤ 336) ∨ (337 ≤ n) by omega) with hb | hb | hb | hb | hb | hb
  · exact cl_case1 n hn hb h R K hh hR hK
  · exact cl_case2 n hn hb h R K hh hR hK
  · exact cl_case3 n hn hb h R K hh hR hK
  · exact cl_case4 n hn hb h R K hh hR hK
  · exact cl_case5 n hn hb h R K hh hR hK
  · exact cl_case6 n hn hb h R K hh hR hK

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
