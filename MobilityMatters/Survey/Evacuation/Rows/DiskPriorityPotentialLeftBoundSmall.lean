module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Survey.Evacuation.Shared.PotlbCoefMulSlope
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundTools
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The elementary inequality behind the potential step, `4 ≤ n ≤ 10`

Subtask of hub task 555 (`pot_step_before_elementary`, `DiskPriorityPotentialLeftBound.lean`):
the same inequality, for `4 ≤ n ≤ 10`. With `A(t) = h + K/(R - cos t)`, `z = y + A(y)`,
`E = h(R-1) + K`, `F = (3/10) h`, `κ = √(F/E)`: `1 ≤ A(y)/h - K/(h√(EF)) (arctan(κz) - arctan(κy))
+ log(A(z)/A(y))/2` for `h = 2(2-√2)π/n`, `R = 1 + 4(√2-1)π/n - h`, `K = (R²-1)/2`, `y ∈ [0, π]`,
`q(cos y) ≤ 0`. Numerical margin (left side minus 1, minimum over `y`, always at `y = ψ*`):
0.036 (worst near n = 8..9 at y = ψ*); 0.050 at n = 4, 0.037 at n = 8, 0.037 at n = 10.
## Proof (interval certificate)

For each `n ∈ {4, …, 10}` (lemmas `potSm_n4` … `potSm_n10`): rational enclosures of
`h = 2(2-√2)π/n` and `r = R - 1 = (√2-1)h` from `3.141592 < π < 3.141593` and
`1.4142135 < √2 < 1.4142136` (`potSm_consts`), and from them of `K = r(r+2)/2`, of
`C0 κ = K/(hE)` and of `κ² = (3/10)h/E` (`potSm_derived`). The arc `q(cos y) ≤ 0` gives
`1 - cos y ≤ s0` with the cubic term kept (`potSm_arc`; sharper than `one_sub_cos_le_of_q`, which
is not enough at `n = 10`), hence `y ≤ y_top`. The range `[0, y_top]` is cut into 6–9 boxes
(55 in all); on a box `[y1, y2]` (`potSm_box`): `G(u, v) = (v-u)/h - C0(arctan κv - arctan κu)`
is increasing in `v` (as `C0 κ h ≤ 1`) and, for fixed `v - u`, in `u`, so
`G(y, y + A(y)) ≥ G(y1, w)` for a rational `w ≤ y1 + A(y2)`; `A(z) ≥ ρ A(y)` with rational `ρ`
from `cos z ≥ -cos(3.141592 - z_r)` and `A(y) ≤ A(y1)`; `log ρ` is bounded by `log_ge_artanh`.
`C0 (arctan κw - arctan κy1)` is split at rational points into 1–3 pieces, each bounded by the
subtraction formula and `arctan_le_taylor9` (`potSm_piece`). Every numerical side condition
is a rational inequality closed by `norm_num`; the smallest certified margin of a box is
`0.0005` (the true margin is `≥ 0.036`).

| source | Lean name | status |
| --- | --- | --- |
| the inequality of task 555 for `4 ≤ n ≤ 10` | `pot_step_before_elementary_small` | PROVED (CONDITIONAL: the Tools subtask lemmas `arctan_le_taylor9`, `arctan_sub_eq_of_nonneg`, `cos_le_taylor8`, `cos_ge_taylor6`, `log_ge_artanh`) |
| one `arctan` piece | `potSm_piece` | PROVED (same condition) |
| one `y`-box | `potSm_box` | PROVED (same condition) |
| arc bound `1 - cos y ≤ s0` from `q(cos y) ≤ 0` | `potSm_arc` | PROVED |
| enclosures of `h, r, K, C0 κ, κ²` | `potSm_consts`, `potSm_derived` | PROVED |

Source: [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13; the potential is the
formalisation's device (hub tasks 532/545/551/555), not a numbered formula of the paper.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- `C0 · κ = K/(hE)` for the arctan coefficient and slope (thin alias of
`MobilityMatters.Survey.Evacuation.Shared.potlb_coef_mul_slope`). -/
lemma potSm_coef_mul_slope (h K E F : ℝ) (hE : 0 < E) (hF : 0 < F) :
    K / (h * Real.sqrt (E * F)) * Real.sqrt (F / E) = K / (h * E) :=
  MobilityMatters.Survey.Evacuation.Shared.potlb_coef_mul_slope h K E F hE hF

/-- One `arctan` piece: `C0 (arctan (t'κ) - arctan (tκ)) ≤ V` from the Taylor bound. -/
lemma potSm_piece {κ C0 t t' Lu ul uu xl xu V : ℝ} (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hLu : C0 * κ ≤ Lu) (hul : ul ≤ κ ^ 2) (huu : κ ^ 2 ≤ uu)
    (ht : 0 ≤ t) (htt : t ≤ t') (hul0 : 0 ≤ ul)
    (hxl : xl * (1 + uu * (t * t')) ^ 2 ≤ ul * (t' - t) ^ 2) (hxl0 : 0 ≤ xl)
    (hxu : uu * (t' - t) ^ 2 ≤ xu * (1 + ul * (t * t')) ^ 2) (hxu0 : 0 ≤ xu)
    (hP : 0 ≤ 1 - xl / 3 + xu ^ 2 / 5 - xl ^ 3 / 7 + xu ^ 4 / 9)
    (hV : Lu * (t' - t) * (1 - xl / 3 + xu ^ 2 / 5 - xl ^ 3 / 7 + xu ^ 4 / 9) ≤
      V * (1 + ul * (t * t'))) :
    C0 * Real.arctan (t' * κ) - C0 * Real.arctan (t * κ) ≤ V := by
  have htk : 0 ≤ t * κ := mul_nonneg ht hκ
  have ht'k : 0 ≤ t' * κ := mul_nonneg (le_trans ht htt) hκ
  have hsub := arctan_sub_eq_of_nonneg htk ht'k
  set D := 1 + t * κ * (t' * κ) with hD
  have hDe : D = 1 + κ ^ 2 * (t * t') := by rw [hD]; ring
  have htt0 : 0 ≤ t * t' := mul_nonneg ht (le_trans ht htt)
  have hDl : 1 + ul * (t * t') ≤ D := by rw [hDe]; nlinarith
  have hDu : D ≤ 1 + uu * (t * t') := by rw [hDe]; nlinarith
  have hDl0 : 0 < 1 + ul * (t * t') := by positivity
  have hD0 : 0 < D := lt_of_lt_of_le hDl0 hDl
  set d := t' - t with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  set x := (t' * κ - t * κ) / D with hx
  have hxe : x = κ * d / D := by rw [hx, hd]; ring
  have hx0 : 0 ≤ x := by rw [hxe]; positivity
  have hx2 : x ^ 2 * D ^ 2 = κ ^ 2 * d ^ 2 := by rw [hxe]; field_simp
  have hxl2 : xl ≤ x ^ 2 := by
    have h1 : xl * D ^ 2 ≤ x ^ 2 * D ^ 2 := by
      rw [hx2]
      have : xl * D ^ 2 ≤ xl * (1 + uu * (t * t')) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0.le hDu 2) hxl0
      nlinarith [mul_le_mul_of_nonneg_right hul (sq_nonneg d)]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hxu2 : x ^ 2 ≤ xu := by
    have h1 : x ^ 2 * D ^ 2 ≤ xu * D ^ 2 := by
      rw [hx2]
      have : xu * (1 + ul * (t * t')) ^ 2 ≤ xu * D ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDl0.le hDl 2) hxu0
      nlinarith [mul_le_mul_of_nonneg_right huu (sq_nonneg d)]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hT := arctan_le_taylor9 hx0
  set u := x ^ 2 with hu
  have hu0 : 0 ≤ u := sq_nonneg x
  have hPP : 1 - u / 3 + u ^ 2 / 5 - u ^ 3 / 7 + u ^ 4 / 9 ≤
      1 - xl / 3 + xu ^ 2 / 5 - xl ^ 3 / 7 + xu ^ 4 / 9 := by
    have a2 : u ^ 2 ≤ xu ^ 2 := pow_le_pow_left₀ hu0 hxu2 2
    have a3 : xl ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hxl0 hxl2 3
    have a4 : u ^ 4 ≤ xu ^ 4 := pow_le_pow_left₀ hu0 hxu2 4
    linarith
  have hTx : x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 =
      x * (1 - u / 3 + u ^ 2 / 5 - u ^ 3 / 7 + u ^ 4 / 9) := by rw [hu]; ring
  have hC0x : C0 * x ≤ Lu * d / (1 + ul * (t * t')) := by
    rw [hxe]
    have e : C0 * (κ * d / D) = (C0 * κ) * d / D := by ring
    rw [e]
    calc (C0 * κ) * d / D ≤ Lu * d / D := by
          apply div_le_div_of_nonneg_right _ hD0.le
          exact mul_le_mul_of_nonneg_right hLu hd0
      _ ≤ Lu * d / (1 + ul * (t * t')) := by
          apply div_le_div_of_nonneg_left _ hDl0 hDl
          exact mul_nonneg (le_trans (mul_nonneg hC0 hκ) hLu) hd0
  have hC0x0 : 0 ≤ C0 * x := mul_nonneg hC0 hx0
  calc C0 * Real.arctan (t' * κ) - C0 * Real.arctan (t * κ)
      = C0 * Real.arctan x := by rw [← mul_sub, hsub]
    _ ≤ C0 * (x * (1 - u / 3 + u ^ 2 / 5 - u ^ 3 / 7 + u ^ 4 / 9)) := by
        rw [← hTx]; exact mul_le_mul_of_nonneg_left hT hC0
    _ = (C0 * x) * (1 - u / 3 + u ^ 2 / 5 - u ^ 3 / 7 + u ^ 4 / 9) := by ring
    _ ≤ (C0 * x) * (1 - xl / 3 + xu ^ 2 / 5 - xl ^ 3 / 7 + xu ^ 4 / 9) :=
        mul_le_mul_of_nonneg_left hPP hC0x0
    _ ≤ (Lu * d / (1 + ul * (t * t'))) * (1 - xl / 3 + xu ^ 2 / 5 - xl ^ 3 / 7 + xu ^ 4 / 9) :=
        mul_le_mul_of_nonneg_right hC0x hP
    _ ≤ V := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hDl0]; exact hV

/-- `cos y ≤ cu` from `y1 ≤ y ≤ π` and the Taylor bound at `y1`. -/
lemma potSm_cos_up {y y1 cu : ℝ} (hy10 : 0 ≤ y1) (hy1 : y1 ≤ y) (hyπ : y ≤ Real.pi)
    (n : 1 - y1 ^ 2 / 2 + y1 ^ 4 / 24 - y1 ^ 6 / 720 + y1 ^ 8 / 40320 ≤ cu) :
    Real.cos y ≤ cu :=
  le_trans (Real.cos_le_cos_of_nonneg_of_le_pi hy10 hyπ hy1) (le_trans (cos_le_taylor8 y1) n)

/-- `cl ≤ cos y` from `0 ≤ y ≤ y2 ≤ 3` and the Taylor bound at `y2`. -/
lemma potSm_cos_lo {y y2 cl : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ y2) (hy23 : y2 ≤ 3)
    (n : cl ≤ 1 - y2 ^ 2 / 2 + y2 ^ 4 / 24 - y2 ^ 6 / 720) : cl ≤ Real.cos y :=
  le_trans n (le_trans (cos_ge_taylor6 y2)
    (Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_gt_three]) hy2))

/-- `y ≤ y2` from `cl ≤ cos y` when `cos y2 < cl`. -/
lemma potSm_y_le {y y2 cl : ℝ} (hyπ : y ≤ Real.pi) (hc : cl ≤ Real.cos y)
    (hy20 : 0 ≤ y2) (n : 1 - y2 ^ 2 / 2 + y2 ^ 4 / 24 - y2 ^ 6 / 720 + y2 ^ 8 / 40320 < cl) :
    y ≤ y2 := by
  by_contra hcon
  push Not at hcon
  have := Real.cos_le_cos_of_nonneg_of_le_pi hy20 hyπ hcon.le
  linarith [cos_le_taylor8 y2]

/-- The bounds on `h` and `r = (√2 - 1) h` for `h = 2(2-√2)π/N`. -/
lemma potSm_consts {N h r hl hu rl ru : ℝ} (hN : 0 < N)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / N) (hr : r = (Real.sqrt 2 - 1) * h)
    (n1 : hl * N ≤ 2 * (2 - 1.4142136) * 3.141592) (n2 : 2 * (2 - 1.4142135) * 3.141593 ≤ hu * N)
    (n3 : rl ≤ 0.4142135 * hl) (n4 : 0.4142136 * hu ≤ ru) (n5 : 0 ≤ hl) :
    hl ≤ h ∧ h ≤ hu ∧ rl ≤ r ∧ r ≤ ru := by
  have hs2lo : (1.4142135 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2hi : Real.sqrt 2 < 1.4142136 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpl := Real.pi_gt_d6
  have hpu := Real.pi_lt_d6
  have hhN : h * N = 2 * (2 - Real.sqrt 2) * Real.pi := by rw [hh]; field_simp
  have hA : 2 * (2 - 1.4142136) * 3.141592 ≤ 2 * (2 - Real.sqrt 2) * Real.pi := by
    have := mul_le_mul (by linarith : (2 : ℝ) * (2 - 1.4142136) ≤ 2 * (2 - Real.sqrt 2))
      hpl.le (by norm_num) (by linarith)
    linarith
  have hB : 2 * (2 - Real.sqrt 2) * Real.pi ≤ 2 * (2 - 1.4142135) * 3.141593 := by
    have := mul_le_mul (by linarith : (2 : ℝ) * (2 - Real.sqrt 2) ≤ 2 * (2 - 1.4142135))
      hpu.le (by linarith [Real.pi_pos]) (by norm_num)
    linarith
  have h1 : hl ≤ h := le_of_mul_le_mul_right (by linarith) hN
  have h2 : h ≤ hu := le_of_mul_le_mul_right (by linarith) hN
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [hr]
    have := mul_le_mul (by linarith : (0.4142135 : ℝ) ≤ Real.sqrt 2 - 1) h1 n5 (by linarith)
    linarith
  · rw [hr]
    have := mul_le_mul (by linarith : Real.sqrt 2 - 1 ≤ (0.4142136 : ℝ)) h2
      (by linarith) (by norm_num)
    linarith

/-- Bounds on `K = r(r+2)/2`, on `C0 κ = K/(hE)` and on `κ² = (3/10)h/E`, `E = hr + K`. -/
lemma potSm_derived {h r K κ C0 hl hu rl ru Kl Ku Lu ul uu : ℝ}
    (hhl : hl ≤ h) (hhu : h ≤ hu) (hrl : rl ≤ r) (hru : r ≤ ru)
    (hK : K = r * (r + 2) / 2) (hC0κ : C0 * κ = K / (h * (h * r + K)))
    (hκ2 : κ ^ 2 = h * (3 / 10) / (h * r + K))
    (p1 : 0 < hl) (p2 : 0 ≤ rl) (p3 : 0 < Kl)
    (n1 : Kl ≤ rl * (rl + 2) / 2) (n2 : ru * (ru + 2) / 2 ≤ Ku)
    (n3 : Ku ≤ Lu * (hl * (hl * rl + Kl))) (n4 : ul * (hu * ru + Ku) ≤ hl * (3 / 10))
    (n5 : hu * (3 / 10) ≤ uu * (hl * rl + Kl)) :
    Kl ≤ K ∧ K ≤ Ku ∧ C0 * κ ≤ Lu ∧ ul ≤ κ ^ 2 ∧ κ ^ 2 ≤ uu := by
  have hKl : Kl ≤ K := by rw [hK]; nlinarith
  have hKu : K ≤ Ku := by rw [hK]; nlinarith
  have hh0 : 0 < h := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hEl : hl * rl + Kl ≤ h * r + K := by nlinarith [mul_le_mul hhl hrl p2 hh0.le]
  have hEu : h * r + K ≤ hu * ru + Ku := by nlinarith [mul_le_mul hhu hru hr0 (by linarith)]
  have hE0 : 0 < h * r + K := by nlinarith [mul_nonneg p1.le p2]
  have hEl0 : 0 < hl * rl + Kl := by nlinarith [mul_nonneg p1.le p2]
  refine ⟨hKl, hKu, ?_, ?_, ?_⟩
  · rw [hC0κ, div_le_iff₀ (by positivity)]
    have : hl * (hl * rl + Kl) ≤ h * (h * r + K) := mul_le_mul hhl hEl hEl0.le hh0.le
    have hLu0 : 0 ≤ Lu := by
      by_contra hc; push Not at hc; nlinarith [mul_pos p1 hEl0]
    nlinarith [mul_le_mul_of_nonneg_left this hLu0]
  · rw [hκ2, le_div_iff₀ hE0]
    have hul0 : ul ≤ 0 ∨ 0 ≤ ul := le_total ul 0
    rcases hul0 with hn | hp
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hEu hp]
  · rw [hκ2, div_le_iff₀ hE0]
    have huu0 : 0 ≤ uu := by
      by_contra hc; push Not at hc; nlinarith [mul_pos p1 hEl0]
    nlinarith [mul_le_mul_of_nonneg_left hEl huu0]

/-- The arc bound `1 - c ≤ s0` from `q(c) ≤ 0`, with the cubic term kept. -/
lemma potSm_arc {h r R K c hl hu rl ru s0 : ℝ} (hR : R = 1 + r) (hK : K = (R ^ 2 - 1) / 2)
    (hhl : hl ≤ h) (hhu : h ≤ hu) (hrl : rl ≤ r) (hru : r ≤ ru) (p1 : 0 < hl) (p2 : 0 ≤ rl)
    (hc1 : c ≤ 1) (hcm1 : -1 ≤ c)
    (hq : h * c ^ 3 - (R * (h * R + K) + 2 * h) * c + (2 * (h * R + K) - K) ≤ 0)
    (n0 : 0 ≤ s0) (n1 : s0 ≤ 1 / 2)
    (n : 0 < (2 * s0 - 2) * (hu * ru ^ 2) + 4 * s0 * (hl * rl) + 2 * s0 ^ 2 * (3 - s0) * hl +
      (s0 - 1) * ru ^ 3 + (3 * s0 - 2) * ru ^ 2 + 2 * s0 * rl) :
    1 - c ≤ s0 := by
  set s := 1 - c with hs
  have hc' : c = 1 - s := by rw [hs]; ring
  rw [hc', hK, hR] at hq
  have hs2 : s ≤ 2 := by rw [hs]; linarith
  have hh0 : 0 < h := by linarith
  have hr0 : 0 ≤ r := by linarith
  by_contra hcon
  push Not at hcon
  have key : 2 * (h * (1 - s) ^ 3 - ((1 + r) * (h * (1 + r) + ((1 + r) ^ 2 - 1) / 2) + 2 * h) *
      (1 - s) + (2 * (h * (1 + r) + ((1 + r) ^ 2 - 1) / 2) - ((1 + r) ^ 2 - 1) / 2)) =
      -2 * h * r ^ 2 - r ^ 3 - 2 * r ^ 2 +
        s * (2 * h * r ^ 2 + 4 * h * r + r ^ 3 + 3 * r ^ 2 + 2 * r) + 2 * h * s ^ 2 * (3 - s) := by
    ring
  have hB0 : 0 ≤ 2 * h * r ^ 2 + 4 * h * r + r ^ 3 + 3 * r ^ 2 + 2 * r := by positivity
  have g1 : s0 * (2 * h * r ^ 2 + 4 * h * r + r ^ 3 + 3 * r ^ 2 + 2 * r) ≤
      s * (2 * h * r ^ 2 + 4 * h * r + r ^ 3 + 3 * r ^ 2 + 2 * r) :=
    mul_le_mul_of_nonneg_right hcon.le hB0
  have g2 : s0 ^ 2 * (3 - s0) ≤ s ^ 2 * (3 - s) := by
    have : s ^ 2 * (3 - s) - s0 ^ 2 * (3 - s0) = (s - s0) * (3 * (s + s0) - (s ^ 2 + s * s0 + s0 ^ 2)) := by ring
    have h3 : 0 ≤ 3 * (s + s0) - (s ^ 2 + s * s0 + s0 ^ 2) := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - s0) h3]
  have g3 : 2 * h * (s0 ^ 2 * (3 - s0)) ≤ 2 * h * (s ^ 2 * (3 - s)) :=
    mul_le_mul_of_nonneg_left g2 (by positivity)
  -- monomial bounds
  have m1 : h * r ^ 2 ≤ hu * ru ^ 2 :=
    mul_le_mul hhu (pow_le_pow_left₀ hr0 hru 2) (sq_nonneg r) (by linarith)
  have m2 : hl * rl ≤ h * r := mul_le_mul hhl hrl p2 hh0.le
  have m3 : r ^ 3 ≤ ru ^ 3 := pow_le_pow_left₀ hr0 hru 3
  have m4 : r ^ 2 ≤ ru ^ 2 := pow_le_pow_left₀ hr0 hru 2
  have c1 : (2 * s0 - 2) * (hu * ru ^ 2) ≤ (2 * s0 - 2) * (h * r ^ 2) :=
    mul_le_mul_of_nonpos_left m1 (by linarith)
  have c2 : 4 * s0 * (hl * rl) ≤ 4 * s0 * (h * r) := mul_le_mul_of_nonneg_left m2 (by linarith)
  have c3 : 2 * s0 ^ 2 * (3 - s0) * hl ≤ 2 * s0 ^ 2 * (3 - s0) * h :=
    mul_le_mul_of_nonneg_left hhl (by have : 0 ≤ 3 - s0 := by linarith
                                      positivity)
  have c4 : (s0 - 1) * ru ^ 3 ≤ (s0 - 1) * r ^ 3 := mul_le_mul_of_nonpos_left m3 (by linarith)
  have c5 : (3 * s0 - 2) * ru ^ 2 ≤ (3 * s0 - 2) * r ^ 2 := mul_le_mul_of_nonpos_left m4 (by linarith)
  have c6 : 2 * s0 * rl ≤ 2 * s0 * r := mul_le_mul_of_nonneg_left hrl (by linarith)
  nlinarith

/-- **One box** `y ∈ [y1, y2]`: the inequality from rational data. -/
lemma potSm_box {h r R K y κ C0 hl hu rl ru Kl Ku y1 y2 cu cl w ahi zr czl ρ S : ℝ}
    (hhl : hl ≤ h) (hhu : h ≤ hu) (hrl : rl ≤ r) (hru : r ≤ ru)
    (hKl : Kl ≤ K) (hKu : K ≤ Ku) (hR : R = 1 + r)
    (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0) (hL1 : C0 * κ * h ≤ 1)
    (hy1 : y1 ≤ y) (hy10 : 0 ≤ y1) (hy2 : y ≤ y2)
    (hcu : Real.cos y ≤ cu) (hcl : cl ≤ Real.cos y)
    (hS : C0 * Real.arctan (w * κ) - C0 * Real.arctan (y1 * κ) ≤ S)
    (p1 : 0 < hl) (p2 : 0 < rl) (p3 : 0 < Kl) (n1 : 0 < 1 + rl - cu)
    (n2 : w - y1 ≤ hl + Kl / (1 + ru - cl)) (n3 : hu + Ku / (1 + rl - cu) ≤ ahi)
    (n4 : y2 + ahi ≤ zr) (n5 : zr ≤ 3.141592)
    (n6 : czl ≤ -(1 - (3.141592 - zr) ^ 2 / 2 + (3.141592 - zr) ^ 4 / 24 -
      (3.141592 - zr) ^ 6 / 720 + (3.141592 - zr) ^ 8 / 40320))
    (n8 : ρ * ahi ≤ hl + Kl / (1 + ru - czl)) (n9 : 0 < ρ) (n10 : ρ ≤ 1) (n11 : y1 ≤ w)
    (nfin : 1 ≤ (w - y1) / hu - S + -2 * ((1 - ρ) / (1 + ρ) + ((1 - ρ) / (1 + ρ)) ^ 3 / 3 +
      ((1 - ρ) / (1 + ρ)) ^ 5 / (5 * (1 - ((1 - ρ) / (1 + ρ)) ^ 2))) / 2) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        C0 * (Real.arctan ((y + (h + K / (R - Real.cos y))) * κ) - Real.arctan (y * κ)) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  have hh0 : 0 < h := by linarith
  have hr0 : 0 < r := by linarith
  have hK0 : 0 < K := by linarith
  have hy0 : 0 ≤ y := by linarith
  set c := Real.cos y with hc
  have hc1 : c ≤ 1 := Real.cos_le_one y
  have hD0 : 0 < R - c := by rw [hR]; linarith
  set a := h + K / (R - c) with ha
  have hcl1 : cl ≤ 1 := le_trans hcl hc1
  have ha_lo : w - y1 ≤ a := by
    have e1 : Kl / (1 + ru - cl) ≤ Kl / (R - c) :=
      div_le_div_of_nonneg_left p3.le hD0 (by rw [hR]; linarith)
    have e2 : Kl / (R - c) ≤ K / (R - c) := div_le_div_of_nonneg_right hKl hD0.le
    rw [ha]; linarith
  have ha_hi : a ≤ ahi := by
    have e1 : K / (R - c) ≤ Ku / (R - c) := div_le_div_of_nonneg_right hKu hD0.le
    have e2 : Ku / (R - c) ≤ Ku / (1 + rl - cu) :=
      div_le_div_of_nonneg_left (by linarith) n1 (by rw [hR]; linarith)
    rw [ha]; linarith
  have ha0 : 0 < a := by
    have : 0 < K / (R - c) := div_pos hK0 hD0
    rw [ha]; linarith
  set z := y + a with hz
  have hz0 : 0 ≤ z := by rw [hz]; linarith
  have hzr : z ≤ zr := by rw [hz]; linarith
  -- cos z
  have hpi := Real.pi_gt_d6
  have hcz : czl ≤ Real.cos z := by
    have q1 : 0 ≤ 3.141592 - zr := by linarith
    have q2 : 3.141592 - zr ≤ Real.pi - z := by linarith
    have q3 : Real.pi - z ≤ Real.pi := by linarith
    have := Real.cos_le_cos_of_nonneg_of_le_pi q1 q3 q2
    have := cos_le_taylor8 (3.141592 - zr)
    have e : Real.cos z = -Real.cos (Real.pi - z) := by rw [Real.cos_pi_sub]; ring
    rw [e]; linarith
  set b := h + K / (R - Real.cos z) with hb
  have hDz0 : 0 < R - Real.cos z := by rw [hR]; linarith [Real.cos_le_one z]
  have hb_lo : hl + Kl / (1 + ru - czl) ≤ b := by
    have e1 : Kl / (1 + ru - czl) ≤ Kl / (R - Real.cos z) :=
      div_le_div_of_nonneg_left p3.le hDz0 (by rw [hR]; linarith)
    have e2 : Kl / (R - Real.cos z) ≤ K / (R - Real.cos z) :=
      div_le_div_of_nonneg_right hKl hDz0.le
    rw [hb]; linarith
  have hb0 : 0 < b := by
    have : 0 < K / (R - Real.cos z) := div_pos hK0 hDz0
    rw [hb]; linarith
  -- the log term
  have hρab : ρ ≤ b / a := by
    rw [le_div_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left ha_hi n9.le
    linarith
  have hlog : -2 * ((1 - ρ) / (1 + ρ) + ((1 - ρ) / (1 + ρ)) ^ 3 / 3 +
      ((1 - ρ) / (1 + ρ)) ^ 5 / (5 * (1 - ((1 - ρ) / (1 + ρ)) ^ 2))) ≤ Real.log (b / a) :=
    le_trans (log_ge_artanh n9 n10) (Real.log_le_log n9 hρab)
  -- step 1: move y down to y1
  have hyk : 0 ≤ y * κ := mul_nonneg hy0 hκ
  have hy1k : 0 ≤ y1 * κ := mul_nonneg hy10 hκ
  have hzk : 0 ≤ z * κ := mul_nonneg hz0 hκ
  have hv0 : 0 ≤ (y1 + a) * κ := mul_nonneg (by linarith) hκ
  have st1 : Real.arctan (z * κ) - Real.arctan (y * κ) ≤
      Real.arctan ((y1 + a) * κ) - Real.arctan (y1 * κ) := by
    rw [arctan_sub_eq_of_nonneg hyk hzk, arctan_sub_eq_of_nonneg hy1k hv0]
    apply Real.arctan_mono
    have e1 : z * κ - y * κ = a * κ := by rw [hz]; ring
    have e2 : (y1 + a) * κ - y1 * κ = a * κ := by ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_left (mul_nonneg ha0.le hκ) (by positivity)
    have : y1 * κ * ((y1 + a) * κ) ≤ y * κ * (z * κ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hy1 hκ)
        (mul_le_mul_of_nonneg_right (by rw [hz]; linarith) hκ) hv0 hyk
    linarith
  -- step 2: shorten the interval to [y1, w]
  have hwk : 0 ≤ w * κ := mul_nonneg (by linarith) hκ
  have hvw : w ≤ y1 + a := by linarith
  have st2 : Real.arctan ((y1 + a) * κ) - Real.arctan (w * κ) ≤ (y1 + a - w) * κ := by
    rw [arctan_sub_eq_of_nonneg hwk hv0]
    have hnum : 0 ≤ (y1 + a) * κ - w * κ := by
      rw [← sub_mul]; exact mul_nonneg (by linarith) hκ
    have hden : 1 ≤ 1 + w * κ * ((y1 + a) * κ) := by
      have := mul_nonneg hwk hv0; linarith
    calc _ ≤ ((y1 + a) * κ - w * κ) / (1 + w * κ * ((y1 + a) * κ)) :=
          Real.arctan_le_self (div_nonneg hnum (by linarith))
      _ ≤ (y1 + a) * κ - w * κ := div_le_self hnum hden
      _ = _ := by ring
  have st3 : C0 * ((y1 + a - w) * κ) ≤ (y1 + a - w) / h := by
    rw [le_div_iff₀ hh0]
    have : C0 * ((y1 + a - w) * κ) * h = (y1 + a - w) * (C0 * κ * h) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ y1 + a - w)
    linarith
  have st4 : (w - y1) / hu ≤ (w - y1) / h :=
    div_le_div_of_nonneg_left (by linarith) hh0 hhu
  have hsplit : a / h = (w - y1) / h + (y1 + a - w) / h := by ring
  have m1 := mul_le_mul_of_nonneg_left st1 hC0
  have m2 := mul_le_mul_of_nonneg_left st2 hC0
  rw [mul_sub] at m1 m2
  linarith


/-- The inequality for `n = 4`: 6 boxes in `y`. -/
lemma potSm_n4 (N h r R K y κ C0 : ℝ) (hN : N = 4)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / N) (hr : r = (Real.sqrt 2 - 1) * h)
    (hR : R = 1 + r) (hK : K = r * (r + 2) / 2) (hC0κ : C0 * κ = K / (h * (h * r + K)))
    (hκ2 : κ ^ 2 = h * (3 / 10) / (h * r + K)) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hL1 : C0 * κ * h ≤ 1) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        C0 * (Real.arctan ((y + (h + K / (R - Real.cos y))) * κ) - Real.arctan (y * κ)) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  subst hN
  obtain ⟨hhl, hhu, hrl, hru⟩ := potSm_consts (hl := (0.920150933 : ℝ)) (hu := (0.920151384 : ℝ))
    (rl := (0.381138938 : ℝ)) (ru := (0.381139218 : ℝ)) (by norm_num) hh hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hKl, hKu, hLu, hul, huu⟩ := potSm_derived (Kl := (0.453772383 : ℝ)) (Ku := (0.45377277 : ℝ))
    (Lu := (0.613006858 : ℝ)) (ul := (0.343135662 : ℝ)) (uu := (0.34313618 : ℝ))
    hhl hhu hrl hru hK hC0κ hκ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK' : K = (R ^ 2 - 1) / 2 := by rw [hK, hR]; ring
  have harc := potSm_arc (s0 := (0.1627 : ℝ)) hR hK' hhl hhu hrl hru (by norm_num) (by norm_num)
    (Real.cos_le_one y) (Real.neg_one_le_cos y) hq (by norm_num) (by norm_num) (by norm_num)
  have hclast : (0.8373 : ℝ) ≤ Real.cos y := by linarith
  have hytop : y ≤ (0.579 : ℝ) := potSm_y_le hyπ hclast (by norm_num) (by norm_num)
  rcases le_or_gt y (0.1447 : ℝ) with hb0 | hb0
  · have hcu : Real.cos y ≤ (1 : ℝ) := potSm_cos_up (y1 := (0 : ℝ)) (by norm_num) hy0 hyπ (by norm_num)
    have hcl : (0.9895492 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb0 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((2.0789 : ℝ) * κ) - C0 * Real.arctan ((0 : ℝ) * κ) ≤ (0.924343 : ℝ) := by
      have p0 := potSm_piece (t := (0 : ℝ)) (t' := (0.6929 : ℝ)) (xl := (0.164743 : ℝ)) (xu := (0.164744 : ℝ))
        (V := (0.403497 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.6929 : ℝ)) (t' := (1.3859 : ℝ)) (xl := (0.093228 : ℝ)) (xu := (0.093229 : ℝ))
        (V := (0.310119 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p2 := potSm_piece (t := (1.3859 : ℝ)) (t' := (2.0789 : ℝ)) (xl := (0.04167 : ℝ)) (xu := (0.041671 : ℝ))
        (V := (0.210727 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0 : ℝ)) (y2 := (0.1447 : ℝ)) (w := (2.0789 : ℝ)) (ahi := (2.110722 : ℝ))
      (zr := (2.256 : ℝ)) (czl := (-0.632832 : ℝ)) (ρ := (0.5426 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hy0 (by norm_num) hb0 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.2895 : ℝ) with hb1 | hb1
  · have hcu : Real.cos y ≤ (0.98954921 : ℝ) := potSm_cos_up (y1 := (0.1447 : ℝ)) (by norm_num) hb0.le hyπ (by norm_num)
    have hcl : (0.95838673 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb1 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((2.1382 : ℝ) * κ) - C0 * Real.arctan ((0.1447 : ℝ) * κ) ≤ (0.850244 : ℝ) := by
      have p0 := potSm_piece (t := (0.1447 : ℝ)) (t' := (0.8092 : ℝ)) (xl := (0.140036 : ℝ)) (xu := (0.140037 : ℝ))
        (V := (0.374729 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.8092 : ℝ)) (t' := (1.4737 : ℝ)) (xl := (0.076297 : ℝ)) (xu := (0.076299 : ℝ))
        (V := (0.282029 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p2 := potSm_piece (t := (1.4737 : ℝ)) (t' := (2.1382 : ℝ)) (xl := (0.034979 : ℝ)) (xu := (0.03498 : ℝ))
        (V := (0.193486 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.1447 : ℝ)) (y2 := (0.2895 : ℝ)) (w := (2.1382 : ℝ)) (ahi := (2.078948 : ℝ))
      (zr := (2.369 : ℝ)) (czl := (-0.716104 : ℝ)) (ρ := (0.5466 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb0.le (by norm_num) hb1 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3618 : ℝ) with hb2 | hb2
  · have hcu : Real.cos y ≤ (0.95838674 : ℝ) := potSm_cos_up (y1 := (0.2895 : ℝ)) (by norm_num) hb1.le hyπ (by norm_num)
    have hcl : (0.9352612 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb2 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((2.2273 : ℝ) * κ) - C0 * Real.arctan ((0.2895 : ℝ) * κ) ≤ (0.783714 : ℝ) := by
      have p0 := potSm_piece (t := (0.2895 : ℝ)) (t' := (1.2584 : ℝ)) (xl := (0.254515 : ℝ)) (xu := (0.254516 : ℝ))
        (V := (0.488999 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.2584 : ℝ)) (t' := (2.2273 : ℝ)) (xl := (0.083701 : ℝ)) (xu := (0.083703 : ℝ))
        (V := (0.294715 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.2895 : ℝ)) (y2 := (0.3618 : ℝ)) (w := (2.2273 : ℝ)) (ahi := (1.99353 : ℝ))
      (zr := (2.356 : ℝ)) (czl := (-0.70697 : ℝ)) (ρ := (0.5705 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb1.le (by norm_num) hb2 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4342 : ℝ) with hb3 | hb3
  · have hcu : Real.cos y ≤ (0.93526122 : ℝ) := potSm_cos_up (y1 := (0.3618 : ℝ)) (by norm_num) hb2.le hyπ (by norm_num)
    have hcl : (0.90720684 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb3 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((2.2394 : ℝ) * κ) - C0 * Real.arctan ((0.3618 : ℝ) * κ) ≤ (0.743669 : ℝ) := by
      have p0 := potSm_piece (t := (0.3618 : ℝ)) (t' := (1.3006 : ℝ)) (xl := (0.224181 : ℝ)) (xu := (0.224182 : ℝ))
        (V := (0.462783 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.3006 : ℝ)) (t' := (2.2394 : ℝ)) (xl := (0.07565 : ℝ)) (xu := (0.075651 : ℝ))
        (V := (0.280886 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3618 : ℝ)) (y2 := (0.4342 : ℝ)) (w := (2.2394 : ℝ)) (ahi := (1.937859 : ℝ))
      (zr := (2.373 : ℝ)) (czl := (-0.718891 : ℝ)) (ρ := (0.5863 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb2.le (by norm_num) hb3 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.5066 : ℝ) with hb4 | hb4
  · have hcu : Real.cos y ≤ (0.90720689 : ℝ) := potSm_cos_up (y1 := (0.4342 : ℝ)) (by norm_num) hb3.le hyπ (by norm_num)
    have hcl : (0.87439915 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb4 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((2.2498 : ℝ) * κ) - C0 * Real.arctan ((0.4342 : ℝ) * κ) ≤ (0.703905 : ℝ) := by
      have p0 := potSm_piece (t := (0.4342 : ℝ)) (t' := (1.342 : ℝ)) (xl := (0.196392 : ℝ)) (xu := (0.196393 : ℝ))
        (V := (0.436554 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.342 : ℝ)) (t' := (2.2498 : ℝ)) (xl := (0.068216 : ℝ)) (xu := (0.068217 : ℝ))
        (V := (0.267351 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.4342 : ℝ)) (y2 := (0.5066 : ℝ)) (w := (2.2498 : ℝ)) (ahi := (1.877616 : ℝ))
      (zr := (2.385 : ℝ)) (czl := (-0.72718 : ℝ)) (ρ := (0.6046 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb3.le (by norm_num) hb4 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcu : Real.cos y ≤ (0.87439927 : ℝ) := potSm_cos_up (y1 := (0.5066 : ℝ)) (by norm_num) hb4.le hyπ (by norm_num)
  have hcl : (0.8373 : ℝ) ≤ Real.cos y := hclast
  have hS : C0 * Real.arctan ((2.2611 : ℝ) * κ) - C0 * Real.arctan ((0.5066 : ℝ) * κ) ≤ (0.665178 : ℝ) := by
    have p0 := potSm_piece (t := (0.5066 : ℝ)) (t' := (1.3838 : ℝ)) (xl := (0.171567 : ℝ)) (xu := (0.171568 : ℝ))
      (V := (0.410953 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := potSm_piece (t := (1.3838 : ℝ)) (t' := (2.2611 : ℝ)) (xl := (0.061417 : ℝ)) (xu := (0.061419 : ℝ))
      (V := (0.254225 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact potSm_box (y1 := (0.5066 : ℝ)) (y2 := (0.579 : ℝ)) (w := (2.2611 : ℝ)) (ahi := (1.815627 : ℝ))
    (zr := (2.395 : ℝ)) (czl := (-0.734008 : ℝ)) (ρ := (0.6249 : ℝ))
    hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb4.le (by norm_num) hytop hcu hcl hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The inequality for `n = 5`: 7 boxes in `y`. -/
lemma potSm_n5 (N h r R K y κ C0 : ℝ) (hN : N = 5)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / N) (hr : r = (Real.sqrt 2 - 1) * h)
    (hR : R = 1 + r) (hK : K = r * (r + 2) / 2) (hC0κ : C0 * κ = K / (h * (h * r + K)))
    (hκ2 : κ ^ 2 = h * (3 / 10) / (h * r + K)) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hL1 : C0 * κ * h ≤ 1) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        C0 * (Real.arctan ((y + (h + K / (R - Real.cos y))) * κ) - Real.arctan (y * κ)) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  subst hN
  obtain ⟨hhl, hhu, hrl, hru⟩ := potSm_consts (hl := (0.736120747 : ℝ)) (hu := (0.736121108 : ℝ))
    (rl := (0.304911151 : ℝ)) (ru := (0.304911375 : ℝ)) (by norm_num) hh hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hKl, hKu, hLu, hul, huu⟩ := potSm_derived (Kl := (0.351396556 : ℝ)) (Ku := (0.351396849 : ℝ))
    (Lu := (0.828974091 : ℝ)) (ul := (0.383497058 : ℝ)) (uu := (0.383497625 : ℝ))
    hhl hhu hrl hru hK hC0κ hκ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK' : K = (R ^ 2 - 1) / 2 := by rw [hK, hR]; ring
  have harc := potSm_arc (s0 := (0.1387 : ℝ)) hR hK' hhl hhu hrl hru (by norm_num) (by norm_num)
    (Real.cos_le_one y) (Real.neg_one_le_cos y) hq (by norm_num) (by norm_num) (by norm_num)
  have hclast : (0.8613 : ℝ) ≤ Real.cos y := by linarith
  have hytop : y ≤ (0.533 : ℝ) := potSm_y_le hyπ hclast (by norm_num) (by norm_num)
  rcases le_or_gt y (0.1332 : ℝ) with hb0 | hb0
  · have hcu : Real.cos y ≤ (1 : ℝ) := potSm_cos_up (y1 := (0 : ℝ)) (by norm_num) hy0 hyπ (by norm_num)
    have hcl : (0.99114198 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb0 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.856 : ℝ) * κ) - C0 * Real.arctan ((0 : ℝ) * κ) ≤ (1.144238 : ℝ) := by
      have p0 := potSm_piece (t := (0 : ℝ)) (t' := (0.6186 : ℝ)) (xl := (0.146751 : ℝ)) (xu := (0.146752 : ℝ))
        (V := (0.489723 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.6186 : ℝ)) (t' := (1.2373 : ℝ)) (xl := (0.087734 : ℝ)) (xu := (0.087735 : ℝ))
        (V := (0.385482 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p2 := potSm_piece (t := (1.2373 : ℝ)) (t' := (1.856 : ℝ)) (xl := (0.041504 : ℝ)) (xu := (0.041505 : ℝ))
        (V := (0.269033 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0 : ℝ)) (y2 := (0.1332 : ℝ)) (w := (1.856 : ℝ)) (ahi := (1.888578 : ℝ))
      (zr := (2.022 : ℝ)) (czl := (-0.436051 : ℝ)) (ρ := (0.4966 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hy0 (by norm_num) hb0 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.2665 : ℝ) with hb1 | hb1
  · have hcu : Real.cos y ≤ (0.99114199 : ℝ) := potSm_cos_up (y1 := (0.1332 : ℝ)) (by norm_num) hb0.le hyπ (by norm_num)
    have hcl : (0.96469855 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb1 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.9021 : ℝ) * κ) - C0 * Real.arctan ((0.1332 : ℝ) * κ) ≤ (1.050375 : ℝ) := by
      have p0 := potSm_piece (t := (0.1332 : ℝ)) (t' := (1.0176 : ℝ)) (xl := (0.271046 : ℝ)) (xu := (0.271047 : ℝ))
        (V := (0.642629 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.0176 : ℝ)) (t' := (1.9021 : ℝ)) (xl := (0.098836 : ℝ)) (xu := (0.098837 : ℝ))
        (V := (0.407746 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.1332 : ℝ)) (y2 := (0.2665 : ℝ)) (w := (1.9021 : ℝ)) (ahi := (1.856043 : ℝ))
      (zr := (2.123 : ℝ)) (czl := (-0.524566 : ℝ)) (ρ := (0.5 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb0.le (by norm_num) hb1 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3331 : ℝ) with hb2 | hb2
  · have hcu : Real.cos y ≤ (0.96469856 : ℝ) := potSm_cos_up (y1 := (0.2665 : ℝ)) (by norm_num) hb1.le hyπ (by norm_num)
    have hcl : (0.94503326 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb2 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.979 : ℝ) * κ) - C0 * Real.arctan ((0.2665 : ℝ) * κ) ≤ (0.967635 : ℝ) := by
      have p0 := potSm_piece (t := (0.2665 : ℝ)) (t' := (1.1227 : ℝ)) (xl := (0.226236 : ℝ)) (xu := (0.226238 : ℝ))
        (V := (0.594345 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.1227 : ℝ)) (t' := (1.979 : ℝ)) (xl := (0.081978 : ℝ)) (xu := (0.08198 : ℝ))
        (V := (0.37329 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.2665 : ℝ)) (y2 := (0.3331 : ℝ)) (w := (1.979 : ℝ)) (ahi := (1.768996 : ℝ))
      (zr := (2.103 : ℝ)) (czl := (-0.507435 : ℝ)) (ρ := (0.5257 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb1.le (by norm_num) hb2 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3997 : ℝ) with hb3 | hb3
  · have hcu : Real.cos y ≤ (0.94503327 : ℝ) := potSm_cos_up (y1 := (0.3331 : ℝ)) (by norm_num) hb2.le hyπ (by norm_num)
    have hcl : (0.92117776 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb3 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.9849 : ℝ) * κ) - C0 * Real.arctan ((0.3331 : ℝ) * κ) ≤ (0.916208 : ℝ) := by
      have p0 := potSm_piece (t := (0.3331 : ℝ)) (t' := (1.159 : ℝ)) (xl := (0.198468 : ℝ)) (xu := (0.19847 : ℝ))
        (V := (0.56104 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.159 : ℝ)) (t' := (1.9849 : ℝ)) (xl := (0.073836 : ℝ)) (xu := (0.073837 : ℝ))
        (V := (0.355168 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3331 : ℝ)) (y2 := (0.3997 : ℝ)) (w := (1.9849 : ℝ)) (ahi := (1.712555 : ℝ))
      (zr := (2.113 : ℝ)) (czl := (-0.516026 : ℝ)) (ρ := (0.5425 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb2.le (by norm_num) hb3 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4663 : ℝ) with hb4 | hb4
  · have hcu : Real.cos y ≤ (0.92117778 : ℝ) := potSm_cos_up (y1 := (0.3997 : ℝ)) (by norm_num) hb3.le hyπ (by norm_num)
    have hcl : (0.8932378 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb4 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.9894 : ℝ) * κ) - C0 * Real.arctan ((0.3997 : ℝ) * κ) ≤ (0.865183 : ℝ) := by
      have p0 := potSm_piece (t := (0.3997 : ℝ)) (t' := (1.1945 : ℝ)) (xl := (0.173075 : ℝ)) (xu := (0.173077 : ℝ))
        (V := (0.527753 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.1945 : ℝ)) (t' := (1.9894 : ℝ)) (xl := (0.066331 : ℝ)) (xu := (0.066332 : ℝ))
        (V := (0.33743 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3997 : ℝ)) (y2 := (0.4663 : ℝ)) (w := (1.9894 : ℝ)) (ahi := (1.651853 : ℝ))
      (zr := (2.119 : ℝ)) (czl := (-0.521156 : ℝ)) (ρ := (0.5621 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb3.le (by norm_num) hb4 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4996 : ℝ) with hb5 | hb5
  · have hcu : Real.cos y ≤ (0.89323787 : ℝ) := potSm_cos_up (y1 := (0.4663 : ℝ)) (by norm_num) hb4.le hyπ (by norm_num)
    have hcl : (0.87777416 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb5 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((2.025 : ℝ) * κ) - C0 * Real.arctan ((0.4663 : ℝ) * κ) ≤ (0.825275 : ℝ) := by
      have p0 := potSm_piece (t := (0.4663 : ℝ)) (t' := (1.2456 : ℝ)) (xl := (0.155775 : ℝ)) (xu := (0.155777 : ℝ))
        (V := (0.503216 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.2456 : ℝ)) (t' := (2.025 : ℝ)) (xl := (0.060191 : ℝ)) (xu := (0.060192 : ℝ))
        (V := (0.322059 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.4663 : ℝ)) (y2 := (0.4996 : ℝ)) (w := (2.025 : ℝ)) (ahi := (1.589703 : ℝ))
      (zr := (2.09 : ℝ)) (czl := (-0.49619 : ℝ)) (ρ := (0.5857 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb4.le (by norm_num) hb5 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcu : Real.cos y ≤ (0.87777427 : ℝ) := potSm_cos_up (y1 := (0.4996 : ℝ)) (by norm_num) hb5.le hyπ (by norm_num)
  have hcl : (0.8613 : ℝ) ≤ Real.cos y := hclast
  have hS : C0 * Real.arctan ((2.0278 : ℝ) * κ) - C0 * Real.arctan ((0.4996 : ℝ) * κ) ≤ (0.800837 : ℝ) := by
    have p0 := potSm_piece (t := (0.4996 : ℝ)) (t' := (1.2637 : ℝ)) (xl := (0.145122 : ℝ)) (xu := (0.145124 : ℝ))
      (V := (0.487233 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := potSm_piece (t := (1.2637 : ℝ)) (t' := (2.0278 : ℝ)) (xl := (0.056955 : ℝ)) (xu := (0.056956 : ℝ))
      (V := (0.313604 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact potSm_box (y1 := (0.4996 : ℝ)) (y2 := (0.533 : ℝ)) (w := (2.0278 : ℝ)) (ahi := (1.558801 : ℝ))
    (zr := (2.092 : ℝ)) (czl := (-0.497926 : ℝ)) (ρ := (0.5972 : ℝ))
    hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb5.le (by norm_num) hytop hcu hcl hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The inequality for `n = 6`: 8 boxes in `y`. -/
lemma potSm_n6 (N h r R K y κ C0 : ℝ) (hN : N = 6)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / N) (hr : r = (Real.sqrt 2 - 1) * h)
    (hR : R = 1 + r) (hK : K = r * (r + 2) / 2) (hC0κ : C0 * κ = K / (h * (h * r + K)))
    (hκ2 : κ ^ 2 = h * (3 / 10) / (h * r + K)) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hL1 : C0 * κ * h ≤ 1) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        C0 * (Real.arctan ((y + (h + K / (R - Real.cos y))) * κ) - Real.arctan (y * κ)) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  subst hN
  obtain ⟨hhl, hhu, hrl, hru⟩ := potSm_consts (hl := (0.613433955 : ℝ)) (hu := (0.613434256 : ℝ))
    (rl := (0.254092625 : ℝ)) (ru := (0.254092812 : ℝ)) (by norm_num) hh hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hKl, hKu, hLu, hul, huu⟩ := potSm_derived (Kl := (0.286374156 : ℝ)) (Ku := (0.286374391 : ℝ))
    (Lu := (1.055614151 : ℝ)) (ul := (0.416128522 : ℝ)) (uu := (0.416129128 : ℝ))
    hhl hhu hrl hru hK hC0κ hκ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK' : K = (R ^ 2 - 1) / 2 := by rw [hK, hR]; ring
  have harc := potSm_arc (s0 := (0.1216 : ℝ)) hR hK' hhl hhu hrl hru (by norm_num) (by norm_num)
    (Real.cos_le_one y) (Real.neg_one_le_cos y) hq (by norm_num) (by norm_num) (by norm_num)
  have hclast : (0.8784 : ℝ) ≤ Real.cos y := by linarith
  have hytop : y ≤ (0.499 : ℝ) := potSm_y_le hyπ hclast (by norm_num) (by norm_num)
  rcases le_or_gt y (0.1247 : ℝ) with hb0 | hb0
  · have hcu : Real.cos y ≤ (1 : ℝ) := potSm_cos_up (y1 := (0 : ℝ)) (by norm_num) hy0 hyπ (by norm_num)
    have hcl : (0.99223502 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb0 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.707 : ℝ) * κ) - C0 * Real.arctan ((0 : ℝ) * κ) ≤ (1.363953 : ℝ) := by
      have p0 := potSm_piece (t := (0 : ℝ)) (t' := (0.569 : ℝ)) (xl := (0.134726 : ℝ)) (xu := (0.134727 : ℝ))
        (V := (0.575663 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.569 : ℝ)) (t' := (1.138 : ℝ)) (xl := (0.083602 : ℝ)) (xu := (0.083603 : ℝ))
        (V := (0.460592 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p2 := potSm_piece (t := (1.138 : ℝ)) (t' := (1.707 : ℝ)) (xl := (0.041198 : ℝ)) (xu := (0.041199 : ℝ))
        (V := (0.327698 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0 : ℝ)) (y2 := (0.1247 : ℝ)) (w := (1.707 : ℝ)) (ahi := (1.740482 : ℝ))
      (zr := (1.866 : ℝ)) (czl := (-0.290939 : ℝ)) (ρ := (0.4589 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hy0 (by norm_num) hb0 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.2495 : ℝ) with hb1 | hb1
  · have hcu : Real.cos y ≤ (0.99223503 : ℝ) := potSm_cos_up (y1 := (0.1247 : ℝ)) (by norm_num) hb0.le hyπ (by norm_num)
    have hcl : (0.969036 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb1 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.7427 : ℝ) * κ) - C0 * Real.arctan ((0.1247 : ℝ) * κ) ≤ (1.249494 : ℝ) := by
      have p0 := potSm_piece (t := (0.1247 : ℝ)) (t' := (0.9337 : ℝ)) (xl := (0.247758 : ℝ)) (xu := (0.247759 : ℝ))
        (V := (0.75583 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9337 : ℝ)) (t' := (1.7427 : ℝ)) (xl := (0.096828 : ℝ)) (xu := (0.096829 : ℝ))
        (V := (0.493664 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.1247 : ℝ)) (y2 := (0.2495 : ℝ)) (w := (1.7427 : ℝ)) (ahi := (1.707061 : ℝ))
      (zr := (1.957 : ℝ)) (czl := (-0.376677 : ℝ)) (ρ := (0.4622 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb0.le (by norm_num) hb1 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3118 : ℝ) with hb2 | hb2
  · have hcu : Real.cos y ≤ (0.96903601 : ℝ) := potSm_cos_up (y1 := (0.2495 : ℝ)) (by norm_num) hb1.le hyπ (by norm_num)
    have hcl : (0.95178291 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb2 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.8102 : ℝ) * κ) - C0 * Real.arctan ((0.2495 : ℝ) * κ) ≤ (1.150481 : ℝ) := by
      have p0 := potSm_piece (t := (0.2495 : ℝ)) (t' := (1.0298 : ℝ)) (xl := (0.206785 : ℝ)) (xu := (0.206786 : ℝ))
        (V := (0.698418 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.0298 : ℝ)) (t' := (1.8102 : ℝ)) (xl := (0.080373 : ℝ)) (xu := (0.080374 : ℝ))
        (V := (0.452063 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.2495 : ℝ)) (y2 := (0.3118 : ℝ)) (w := (1.8102 : ℝ)) (ahi := (1.618058 : ℝ))
      (zr := (1.93 : ℝ)) (czl := (-0.351532 : ℝ)) (ρ := (0.4893 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb1.le (by norm_num) hb2 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3742 : ℝ) with hb3 | hb3
  · have hcu : Real.cos y ≤ (0.95178293 : ℝ) := potSm_cos_up (y1 := (0.3118 : ℝ)) (by norm_num) hb2.le hyπ (by norm_num)
    have hcl : (0.93080033 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb3 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.811 : ℝ) * κ) - C0 * Real.arctan ((0.3118 : ℝ) * κ) ≤ (1.087156 : ℝ) := by
      have p0 := potSm_piece (t := (0.3118 : ℝ)) (t' := (1.0614 : ℝ)) (xl := (0.180642 : ℝ)) (xu := (0.180643 : ℝ))
        (V := (0.657663 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.0614 : ℝ)) (t' := (1.811 : ℝ)) (xl := (0.072176 : ℝ)) (xu := (0.072178 : ℝ))
        (V := (0.429493 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3118 : ℝ)) (y2 := (0.3742 : ℝ)) (w := (1.811 : ℝ)) (ahi := (1.560723 : ℝ))
      (zr := (1.935 : ℝ)) (czl := (-0.356208 : ℝ)) (ρ := (0.5069 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb2.le (by norm_num) hb3 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4054 : ℝ) with hb4 | hb4
  · have hcu : Real.cos y ≤ (0.93080035 : ℝ) := potSm_cos_up (y1 := (0.3742 : ℝ)) (by norm_num) hb3.le hyπ (by norm_num)
    have hcl : (0.91894469 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb4 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.8421 : ℝ) * κ) - C0 * Real.arctan ((0.3742 : ℝ) * κ) ≤ (1.038109 : ℝ) := by
      have p0 := potSm_piece (t := (0.3742 : ℝ)) (t' := (1.1081 : ℝ)) (xl := (0.163019 : ℝ)) (xu := (0.16302 : ℝ))
        (V := (0.627963 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.1081 : ℝ)) (t' := (1.8421 : ℝ)) (xl := (0.065546 : ℝ)) (xu := (0.065547 : ℝ))
        (V := (0.410146 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3742 : ℝ)) (y2 := (0.4054 : ℝ)) (w := (1.8421 : ℝ)) (ahi := (1.499241 : ℝ))
      (zr := (1.905 : ℝ)) (czl := (-0.32802 : ℝ)) (ρ := (0.5298 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb3.le (by norm_num) hb4 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4366 : ℝ) with hb5 | hb5
  · have hcu : Real.cos y ≤ (0.91894472 : ℝ) := potSm_cos_up (y1 := (0.4054 : ℝ)) (by norm_num) hb4.le hyπ (by norm_num)
    have hcl : (0.90619459 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb5 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.8419 : ℝ) * κ) - C0 * Real.arctan ((0.4054 : ℝ) * κ) ≤ (1.007043 : ℝ) := by
      have p0 := potSm_piece (t := (0.4054 : ℝ)) (t' := (1.1236 : ℝ)) (xl := (0.151688 : ℝ)) (xu := (0.151689 : ℝ))
        (V := (0.607763 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.1236 : ℝ)) (t' := (1.8419 : ℝ)) (xl := (0.061979 : ℝ)) (xu := (0.061981 : ℝ))
        (V := (0.39928 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.4054 : ℝ)) (y2 := (0.4366 : ℝ)) (w := (1.8419 : ℝ)) (ahi := (1.467906 : ℝ))
      (zr := (1.905 : ℝ)) (czl := (-0.32802 : ℝ)) (ρ := (0.5412 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb4.le (by norm_num) hb5 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4678 : ℝ) with hb6 | hb6
  · have hcu : Real.cos y ≤ (0.90619463 : ℝ) := potSm_cos_up (y1 := (0.4366 : ℝ)) (by norm_num) hb5.le hyπ (by norm_num)
    have hcl : (0.89256242 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb6 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.8421 : ℝ) * κ) - C0 * Real.arctan ((0.4366 : ℝ) * κ) ≤ (0.976458 : ℝ) := by
      have p0 := potSm_piece (t := (0.4366 : ℝ)) (t' := (1.1393 : ℝ)) (xl := (0.141045 : ℝ)) (xu := (0.141046 : ℝ))
        (V := (0.587903 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.1393 : ℝ)) (t' := (1.8421 : ℝ)) (xl := (0.058568 : ℝ)) (xu := (0.058569 : ℝ))
        (V := (0.388555 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.4366 : ℝ)) (y2 := (0.4678 : ℝ)) (w := (1.8421 : ℝ)) (ahi := (1.436591 : ℝ))
      (zr := (1.905 : ℝ)) (czl := (-0.32802 : ℝ)) (ρ := (0.553 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb5.le (by norm_num) hb6 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcu : Real.cos y ≤ (0.89256248 : ℝ) := potSm_cos_up (y1 := (0.4678 : ℝ)) (by norm_num) hb6.le hyπ (by norm_num)
  have hcl : (0.8784 : ℝ) ≤ Real.cos y := hclast
  have hS : C0 * Real.arctan ((1.8434 : ℝ) * κ) - C0 * Real.arctan ((0.4678 : ℝ) * κ) ≤ (0.946673 : ℝ) := by
    have p0 := potSm_piece (t := (0.4678 : ℝ)) (t' := (1.1556 : ℝ)) (xl := (0.131193 : ℝ)) (xu := (0.131194 : ℝ))
      (V := (0.568666 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := potSm_piece (t := (1.1556 : ℝ)) (t' := (1.8434 : ℝ)) (xl := (0.055317 : ℝ)) (xu := (0.055318 : ℝ))
      (V := (0.378007 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact potSm_box (y1 := (0.4678 : ℝ)) (y2 := (0.499 : ℝ)) (w := (1.8434 : ℝ)) (ahi := (1.405552 : ℝ))
    (zr := (1.905 : ℝ)) (czl := (-0.32802 : ℝ)) (ρ := (0.5652 : ℝ))
    hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb6.le (by norm_num) hytop hcu hcl hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The inequality for `n = 7`: 8 boxes in `y`. -/
lemma potSm_n7 (N h r R K y κ C0 : ℝ) (hN : N = 7)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / N) (hr : r = (Real.sqrt 2 - 1) * h)
    (hR : R = 1 + r) (hK : K = r * (r + 2) / 2) (hC0κ : C0 * κ = K / (h * (h * r + K)))
    (hκ2 : κ ^ 2 = h * (3 / 10) / (h * r + K)) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hL1 : C0 * κ * h ≤ 1) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        C0 * (Real.arctan ((y + (h + K / (R - Real.cos y))) * κ) - Real.arctan (y * κ)) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  subst hN
  obtain ⟨hhl, hhu, hrl, hru⟩ := potSm_consts (hl := (0.525800533 : ℝ)) (hu := (0.525800791 : ℝ))
    (rl := (0.217793679 : ℝ)) (ru := (0.217793839 : ℝ)) (by norm_num) hh hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hKl, hKu, hLu, hul, huu⟩ := potSm_derived (Kl := (0.241510722 : ℝ)) (Ku := (0.241510918 : ℝ))
    (Lu := (1.290128923 : ℝ)) (ul := (0.443056621 : ℝ)) (uu := (0.443057258 : ℝ))
    hhl hhu hrl hru hK hC0κ hκ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK' : K = (R ^ 2 - 1) / 2 := by rw [hK, hR]; ring
  have harc := potSm_arc (s0 := (0.1089 : ℝ)) hR hK' hhl hhu hrl hru (by norm_num) (by norm_num)
    (Real.cos_le_one y) (Real.neg_one_le_cos y) hq (by norm_num) (by norm_num) (by norm_num)
  have hclast : (0.8911 : ℝ) ≤ Real.cos y := by linarith
  have hytop : y ≤ (0.472 : ℝ) := potSm_y_le hyπ hclast (by norm_num) (by norm_num)
  rcases le_or_gt y (0.118 : ℝ) with hb0 | hb0
  · have hcu : Real.cos y ≤ (1 : ℝ) := potSm_cos_up (y1 := (0 : ℝ)) (by norm_num) hy0 hyπ (by norm_num)
    have hcl : (0.99304607 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb0 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.6003 : ℝ) * κ) - C0 * Real.arctan ((0 : ℝ) * κ) ≤ (1.58345 : ℝ) := by
      have p0 := potSm_piece (t := (0 : ℝ)) (t' := (0.5334 : ℝ)) (xl := (0.126056 : ℝ)) (xu := (0.126057 : ℝ))
        (V := (0.661249 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.5334 : ℝ)) (t' := (1.0668 : ℝ)) (xl := (0.080404 : ℝ)) (xu := (0.080405 : ℝ))
        (V := (0.535538 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p2 := potSm_piece (t := (1.0668 : ℝ)) (t' := (1.6003 : ℝ)) (xl := (0.040877 : ℝ)) (xu := (0.040878 : ℝ))
        (V := (0.386663 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0 : ℝ)) (y2 := (0.118 : ℝ)) (w := (1.6003 : ℝ)) (ahi := (1.634699 : ℝ))
      (zr := (1.753 : ℝ)) (czl := (-0.181206 : ℝ)) (ρ := (0.4272 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hy0 (by norm_num) hb0 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.236 : ℝ) with hb1 | hb1
  · have hcu : Real.cos y ≤ (0.99304608 : ℝ) := potSm_cos_up (y1 := (0.118 : ℝ)) (by norm_num) hb0.le hyπ (by norm_num)
    have hcl : (0.97228101 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb1 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.6274 : ℝ) * κ) - C0 * Real.arctan ((0.118 : ℝ) * κ) ≤ (1.447803 : ℝ) := by
      have p0 := potSm_piece (t := (0.118 : ℝ)) (t' := (0.8727 : ℝ)) (xl := (0.23081 : ℝ)) (xu := (0.230811 : ℝ))
        (V := (0.868113 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.8727 : ℝ)) (t' := (1.6274 : ℝ)) (xl := (0.095068 : ℝ)) (xu := (0.095069 : ℝ))
        (V := (0.57969 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.118 : ℝ)) (y2 := (0.236 : ℝ)) (w := (1.6274 : ℝ)) (ahi := (1.600389 : ℝ))
      (zr := (1.837 : ℝ)) (czl := (-0.263076 : ℝ)) (ρ := (0.4304 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb0.le (by norm_num) hb1 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.295 : ℝ) with hb2 | hb2
  · have hcu : Real.cos y ≤ (0.97228102 : ℝ) := potSm_cos_up (y1 := (0.236 : ℝ)) (by norm_num) hb1.le hyπ (by norm_num)
    have hcl : (0.95680214 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb2 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.6871 : ℝ) * κ) - C0 * Real.arctan ((0.236 : ℝ) * κ) ≤ (1.332441 : ℝ) := by
      have p0 := potSm_piece (t := (0.236 : ℝ)) (t' := (0.9615 : ℝ)) (xl := (0.192542 : ℝ)) (xu := (0.192543 : ℝ))
        (V := (0.801469 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9615 : ℝ)) (t' := (1.6871 : ℝ)) (xl := (0.078968 : ℝ)) (xu := (0.078969 : ℝ))
        (V := (0.530972 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.236 : ℝ)) (y2 := (0.295 : ℝ)) (w := (1.6871 : ℝ)) (ahi := (1.509502 : ℝ))
      (zr := (1.805 : ℝ)) (czl := (-0.232075 : ℝ)) (ρ := (0.4586 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb1.le (by norm_num) hb2 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.354 : ℝ) with hb3 | hb3
  · have hcu : Real.cos y ≤ (0.95680215 : ℝ) := potSm_cos_up (y1 := (0.295 : ℝ)) (by norm_num) hb2.le hyπ (by norm_num)
    have hcl : (0.9379936 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb3 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.6839 : ℝ) * κ) - C0 * Real.arctan ((0.295 : ℝ) * κ) ≤ (1.2568 : ℝ) := by
      have p0 := potSm_piece (t := (0.295 : ℝ)) (t' := (0.9894 : ℝ)) (xl := (0.167512 : ℝ)) (xu := (0.167513 : ℝ))
        (V := (0.752976 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9894 : ℝ)) (t' := (1.6839 : ℝ)) (xl := (0.070733 : ℝ)) (xu := (0.070734 : ℝ))
        (V := (0.503824 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.295 : ℝ)) (y2 := (0.354 : ℝ)) (w := (1.6839 : ℝ)) (ahi := (1.451161 : ℝ))
      (zr := (1.806 : ℝ)) (czl := (-0.233047 : ℝ)) (ρ := (0.477 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb2.le (by norm_num) hb3 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3835 : ℝ) with hb4 | hb4
  · have hcu : Real.cos y ≤ (0.93799362 : ℝ) := potSm_cos_up (y1 := (0.354 : ℝ)) (by norm_num) hb3.le hyπ (by norm_num)
    have hcl : (0.92736071 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb4 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.7113 : ℝ) * κ) - C0 * Real.arctan ((0.354 : ℝ) * κ) ≤ (1.199605 : ℝ) := by
      have p0 := potSm_piece (t := (0.354 : ℝ)) (t' := (1.0326 : ℝ)) (xl := (0.151115 : ℝ)) (xu := (0.151116 : ℝ))
        (V := (0.718617 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.0326 : ℝ)) (t' := (1.7113 : ℝ)) (xl := (0.064202 : ℝ)) (xu := (0.064203 : ℝ))
        (V := (0.480988 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.354 : ℝ)) (y2 := (0.3835 : ℝ)) (w := (1.7113 : ℝ)) (ahi := (1.388957 : ℝ))
      (zr := (1.773 : ℝ)) (czl := (-0.200836 : ℝ)) (ρ := (0.5011 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb3.le (by norm_num) hb4 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.413 : ℝ) with hb5 | hb5
  · have hcu : Real.cos y ≤ (0.92736073 : ℝ) := potSm_cos_up (y1 := (0.3835 : ℝ)) (by norm_num) hb4.le hyπ (by norm_num)
    have hcl : (0.91592084 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb5 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.7093 : ℝ) * κ) - C0 * Real.arctan ((0.3835 : ℝ) * κ) ≤ (1.162584 : ℝ) := by
      have p0 := potSm_piece (t := (0.3835 : ℝ)) (t' := (1.0464 : ℝ)) (xl := (0.14035 : ℝ)) (xu := (0.140352 : ℝ))
        (V := (0.69476 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.0464 : ℝ)) (t' := (1.7093 : ℝ)) (xl := (0.060597 : ℝ)) (xu := (0.060599 : ℝ))
        (V := (0.467824 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3835 : ℝ)) (y2 := (0.413 : ℝ)) (w := (1.7093 : ℝ)) (ahi := (1.357356 : ℝ))
      (zr := (1.771 : ℝ)) (czl := (-0.198876 : ℝ)) (ρ := (0.5129 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb4.le (by norm_num) hb5 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4425 : ℝ) with hb6 | hb6
  · have hcu : Real.cos y ≤ (0.91592087 : ℝ) := potSm_cos_up (y1 := (0.413 : ℝ)) (by norm_num) hb5.le hyπ (by norm_num)
    have hcl : (0.90368395 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb6 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.7076 : ℝ) * κ) - C0 * Real.arctan ((0.413 : ℝ) * κ) ≤ (1.126067 : ℝ) := by
      have p0 := potSm_piece (t := (0.413 : ℝ)) (t' := (1.0603 : ℝ)) (xl := (0.130211 : ℝ)) (xu := (0.130212 : ℝ))
        (V := (0.671222 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (1.0603 : ℝ)) (t' := (1.7076 : ℝ)) (xl := (0.057157 : ℝ)) (xu := (0.057158 : ℝ))
        (V := (0.454845 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.413 : ℝ)) (y2 := (0.4425 : ℝ)) (w := (1.7076 : ℝ)) (ahi := (1.325843 : ℝ))
      (zr := (1.769 : ℝ)) (czl := (-0.196916 : ℝ)) (ρ := (0.5253 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb5.le (by norm_num) hb6 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcu : Real.cos y ≤ (0.90368399 : ℝ) := potSm_cos_up (y1 := (0.4425 : ℝ)) (by norm_num) hb6.le hyπ (by norm_num)
  have hcl : (0.8911 : ℝ) ≤ Real.cos y := hclast
  have hS : C0 * Real.arctan ((1.7075 : ℝ) * κ) - C0 * Real.arctan ((0.4425 : ℝ) * κ) ≤ (1.090806 : ℝ) := by
    have p0 := potSm_piece (t := (0.4425 : ℝ)) (t' := (1.075 : ℝ)) (xl := (0.120911 : ℝ)) (xu := (0.120912 : ℝ))
      (V := (0.648618 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := potSm_piece (t := (1.075 : ℝ)) (t' := (1.7075 : ℝ)) (xl := (0.053908 : ℝ)) (xu := (0.05391 : ℝ))
      (V := (0.442188 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact potSm_box (y1 := (0.4425 : ℝ)) (y2 := (0.472 : ℝ)) (w := (1.7075 : ℝ)) (ahi := (1.294676 : ℝ))
    (zr := (1.767 : ℝ)) (czl := (-0.194955 : ℝ)) (ρ := (0.5381 : ℝ))
    hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb6.le (by norm_num) hytop hcu hcl hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The inequality for `n = 8`: 8 boxes in `y`. -/
lemma potSm_n8 (N h r R K y κ C0 : ℝ) (hN : N = 8)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / N) (hr : r = (Real.sqrt 2 - 1) * h)
    (hR : R = 1 + r) (hK : K = r * (r + 2) / 2) (hC0κ : C0 * κ = K / (h * (h * r + K)))
    (hκ2 : κ ^ 2 = h * (3 / 10) / (h * r + K)) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hL1 : C0 * κ * h ≤ 1) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        C0 * (Real.arctan ((y + (h + K / (R - Real.cos y))) * κ) - Real.arctan (y * κ)) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  subst hN
  obtain ⟨hhl, hhu, hrl, hru⟩ := potSm_consts (hl := (0.460075466 : ℝ)) (hu := (0.460075692 : ℝ))
    (rl := (0.190569469 : ℝ)) (ru := (0.190569609 : ℝ)) (by norm_num) hh hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hKl, hKu, hLu, hul, huu⟩ := potSm_derived (Kl := (0.20872783 : ℝ)) (Ku := (0.208727997 : ℝ))
    (Lu := (1.530619795 : ℝ)) (ul := (0.465656448 : ℝ)) (uu := (0.465657109 : ℝ))
    hhl hhu hrl hru hK hC0κ hκ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK' : K = (R ^ 2 - 1) / 2 := by rw [hK, hR]; ring
  have harc := potSm_arc (s0 := (0.0988 : ℝ)) hR hK' hhl hhu hrl hru (by norm_num) (by norm_num)
    (Real.cos_le_one y) (Real.neg_one_le_cos y) hq (by norm_num) (by norm_num) (by norm_num)
  have hclast : (0.9012 : ℝ) ≤ Real.cos y := by linarith
  have hytop : y ≤ (0.449 : ℝ) := potSm_y_le hyπ hclast (by norm_num) (by norm_num)
  rcases le_or_gt y (0.1122 : ℝ) with hb0 | hb0
  · have hcu : Real.cos y ≤ (1 : ℝ) := potSm_cos_up (y1 := (0 : ℝ)) (by norm_num) hy0 hyπ (by norm_num)
    have hcl : (0.99371218 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb0 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.5203 : ℝ) * κ) - C0 * Real.arctan ((0 : ℝ) * κ) ≤ (1.802884 : ℝ) := by
      have p0 := potSm_piece (t := (0 : ℝ)) (t' := (0.5067 : ℝ)) (xl := (0.119554 : ℝ)) (xu := (0.119556 : ℝ))
        (V := (0.746704 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.5067 : ℝ)) (t' := (1.0135 : ℝ)) (xl := (0.077893 : ℝ)) (xu := (0.077894 : ℝ))
        (V := (0.610483 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p2 := potSm_piece (t := (1.0135 : ℝ)) (t' := (1.5203 : ℝ)) (xl := (0.040545 : ℝ)) (xu := (0.040547 : ℝ))
        (V := (0.445697 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0 : ℝ)) (y2 := (0.1122 : ℝ)) (w := (1.5203 : ℝ)) (ahi := (1.555362 : ℝ))
      (zr := (1.668 : ℝ)) (czl := (-0.097065 : ℝ)) (ρ := (0.4 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hy0 (by norm_num) hb0 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.2245 : ℝ) with hb1 | hb1
  · have hcu : Real.cos y ≤ (0.99371219 : ℝ) := potSm_cos_up (y1 := (0.1122 : ℝ)) (by norm_num) hb0.le hyπ (by norm_num)
    have hcl : (0.97490553 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb1 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.5401 : ℝ) * κ) - C0 * Real.arctan ((0.1122 : ℝ) * κ) ≤ (1.646019 : ℝ) := by
      have p0 := potSm_piece (t := (0.1122 : ℝ)) (t' := (0.8261 : ℝ)) (xl := (0.21809 : ℝ)) (xu := (0.218092 : ℝ))
        (V := (0.980025 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.8261 : ℝ)) (t' := (1.5401 : ℝ)) (xl := (0.093612 : ℝ)) (xu := (0.093613 : ℝ))
        (V := (0.665994 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.1122 : ℝ)) (y2 := (0.2245 : ℝ)) (w := (1.5401 : ℝ)) (ahi := (1.520377 : ℝ))
      (zr := (1.745 : ℝ)) (czl := (-0.173333 : ℝ)) (ρ := (0.4032 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb0.le (by norm_num) hb1 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.2806 : ℝ) with hb2 | hb2
  · have hcu : Real.cos y ≤ (0.97490554 : ℝ) := potSm_cos_up (y1 := (0.2245 : ℝ)) (by norm_num) hb1.le hyπ (by norm_num)
    have hcl : (0.96088945 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb2 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.5933 : ℝ) * κ) - C0 * Real.arctan ((0.2245 : ℝ) * κ) ≤ (1.514423 : ℝ) := by
      have p0 := potSm_piece (t := (0.2245 : ℝ)) (t' := (0.9089 : ℝ)) (xl := (0.181904 : ℝ)) (xu := (0.181906 : ℝ))
        (V := (0.904277 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9089 : ℝ)) (t' := (1.5933 : ℝ)) (xl := (0.077803 : ℝ)) (xu := (0.077804 : ℝ))
        (V := (0.610146 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.2245 : ℝ)) (y2 := (0.2806 : ℝ)) (w := (1.5933 : ℝ)) (ahi := (1.427915 : ℝ))
      (zr := (1.709 : ℝ)) (czl := (-0.137775 : ℝ)) (ρ := (0.4322 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb1.le (by norm_num) hb2 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3367 : ℝ) with hb3 | hb3
  · have hcu : Real.cos y ≤ (0.96088946 : ℝ) := potSm_cos_up (y1 := (0.2806 : ℝ)) (by norm_num) hb2.le hyπ (by norm_num)
    have hcl : (0.94385003 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb3 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.5866 : ℝ) * κ) - C0 * Real.arctan ((0.2806 : ℝ) * κ) ≤ (1.426322 : ℝ) := by
      have p0 := potSm_piece (t := (0.2806 : ℝ)) (t' := (0.9336 : ℝ)) (xl := (0.15773 : ℝ)) (xu := (0.157731 : ℝ))
        (V := (0.847984 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9336 : ℝ)) (t' := (1.5866 : ℝ)) (xl := (0.069541 : ℝ)) (xu := (0.069542 : ℝ))
        (V := (0.578338 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.2806 : ℝ)) (y2 := (0.3367 : ℝ)) (w := (1.5866 : ℝ)) (ahi := (1.368854 : ℝ))
      (zr := (1.706 : ℝ)) (czl := (-0.134803 : ℝ)) (ρ := (0.4511 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb2.le (by norm_num) hb3 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3647 : ℝ) with hb4 | hb4
  · have hcu : Real.cos y ≤ (0.94385004 : ℝ) := potSm_cos_up (y1 := (0.3367 : ℝ)) (by norm_num) hb3.le hyπ (by norm_num)
    have hcl : (0.93423079 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb4 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.611 : ℝ) * κ) - C0 * Real.arctan ((0.3367 : ℝ) * κ) ≤ (1.361158 : ℝ) := by
      have p0 := potSm_piece (t := (0.3367 : ℝ)) (t' := (0.9738 : ℝ)) (xl := (0.142253 : ℝ)) (xu := (0.142255 : ℝ))
        (V := (0.808993 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9738 : ℝ)) (t' := (1.611 : ℝ)) (xl := (0.063134 : ℝ)) (xu := (0.063135 : ℝ))
        (V := (0.552165 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3367 : ℝ)) (y2 := (0.3647 : ℝ)) (w := (1.611 : ℝ)) (ahi := (1.30609 : ℝ))
      (zr := (1.671 : ℝ)) (czl := (-0.10005 : ℝ)) (ρ := (0.476 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb3.le (by norm_num) hb4 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3928 : ℝ) with hb5 | hb5
  · have hcu : Real.cos y ≤ (0.93423081 : ℝ) := potSm_cos_up (y1 := (0.3647 : ℝ)) (by norm_num) hb4.le hyπ (by norm_num)
    have hcl : (0.92384089 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb5 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.6073 : ℝ) * κ) - C0 * Real.arctan ((0.3647 : ℝ) * κ) ≤ (1.318053 : ℝ) := by
      have p0 := potSm_piece (t := (0.3647 : ℝ)) (t' := (0.986 : ℝ)) (xl := (0.131884 : ℝ)) (xu := (0.131885 : ℝ))
        (V := (0.78136 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.986 : ℝ)) (t' := (1.6073 : ℝ)) (xl := (0.059508 : ℝ)) (xu := (0.05951 : ℝ))
        (V := (0.536693 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3647 : ℝ)) (y2 := (0.3928 : ℝ)) (w := (1.6073 : ℝ)) (ahi := (1.274343 : ℝ))
      (zr := (1.668 : ℝ)) (czl := (-0.097065 : ℝ)) (ρ := (0.4882 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb4.le (by norm_num) hb5 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4209 : ℝ) with hb6 | hb6
  · have hcu : Real.cos y ≤ (0.92384091 : ℝ) := potSm_cos_up (y1 := (0.3928 : ℝ)) (by norm_num) hb5.le hyπ (by norm_num)
    have hcl : (0.91272156 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb6 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.6041 : ℝ) * κ) - C0 * Real.arctan ((0.3928 : ℝ) * κ) ≤ (1.275511 : ℝ) := by
      have p0 := potSm_piece (t := (0.3928 : ℝ)) (t' := (0.9984 : ℝ)) (xl := (0.122109 : ℝ)) (xu := (0.12211 : ℝ))
        (V := (0.754057 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9984 : ℝ)) (t' := (1.6041 : ℝ)) (xl := (0.056054 : ℝ)) (xu := (0.056055 : ℝ))
        (V := (0.521454 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3928 : ℝ)) (y2 := (0.4209 : ℝ)) (w := (1.6041 : ℝ)) (ahi := (1.242625 : ℝ))
      (zr := (1.664 : ℝ)) (czl := (-0.093083 : ℝ)) (ρ := (0.5011 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb5.le (by norm_num) hb6 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcu : Real.cos y ≤ (0.91272159 : ℝ) := potSm_cos_up (y1 := (0.4209 : ℝ)) (by norm_num) hb6.le hyπ (by norm_num)
  have hcl : (0.9012 : ℝ) ≤ Real.cos y := hclast
  have hS : C0 * Real.arctan ((1.6022 : ℝ) * κ) - C0 * Real.arctan ((0.4209 : ℝ) * κ) ≤ (1.234254 : ℝ) := by
    have p0 := potSm_piece (t := (0.4209 : ℝ)) (t' := (1.0115 : ℝ)) (xl := (0.113124 : ℝ)) (xu := (0.113126 : ℝ))
      (V := (0.727762 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := potSm_piece (t := (1.0115 : ℝ)) (t' := (1.6022 : ℝ)) (xl := (0.052773 : ℝ)) (xu := (0.052774 : ℝ))
      (V := (0.506492 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact potSm_box (y1 := (0.4209 : ℝ)) (y2 := (0.449 : ℝ)) (w := (1.6022 : ℝ)) (ahi := (1.211307 : ℝ))
    (zr := (1.661 : ℝ)) (czl := (-0.090096 : ℝ)) (ρ := (0.5143 : ℝ))
    hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb6.le (by norm_num) hytop hcu hcl hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The inequality for `n = 9`: 9 boxes in `y`. -/
lemma potSm_n9 (N h r R K y κ C0 : ℝ) (hN : N = 9)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / N) (hr : r = (Real.sqrt 2 - 1) * h)
    (hR : R = 1 + r) (hK : K = r * (r + 2) / 2) (hC0κ : C0 * κ = K / (h * (h * r + K)))
    (hκ2 : κ ^ 2 = h * (3 / 10) / (h * r + K)) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hL1 : C0 * κ * h ≤ 1) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        C0 * (Real.arctan ((y + (h + K / (R - Real.cos y))) * κ) - Real.arctan (y * κ)) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  subst hN
  obtain ⟨hhl, hhu, hrl, hru⟩ := potSm_consts (hl := (0.40895597 : ℝ)) (hu := (0.408956171 : ℝ))
    (rl := (0.169395083 : ℝ)) (ru := (0.169395208 : ℝ)) (by norm_num) hh hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hKl, hKu, hLu, hul, huu⟩ := potSm_derived (Kl := (0.18374243 : ℝ)) (Ku := (0.183742577 : ℝ))
    (Lu := (1.775753121 : ℝ)) (ul := (0.484893926 : ℝ)) (uu := (0.48489461 : ℝ))
    hhl hhu hrl hru hK hC0κ hκ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK' : K = (R ^ 2 - 1) / 2 := by rw [hK, hR]; ring
  have harc := potSm_arc (s0 := (0.0908 : ℝ)) hR hK' hhl hhu hrl hru (by norm_num) (by norm_num)
    (Real.cos_le_one y) (Real.neg_one_le_cos y) hq (by norm_num) (by norm_num) (by norm_num)
  have hclast : (0.9092 : ℝ) ≤ Real.cos y := by linarith
  have hytop : y ≤ (0.43 : ℝ) := potSm_y_le hyπ hclast (by norm_num) (by norm_num)
  rcases le_or_gt y (0.1075 : ℝ) with hb0 | hb0
  · have hcu : Real.cos y ≤ (1 : ℝ) := potSm_cos_up (y1 := (0 : ℝ)) (by norm_num) hy0 hyπ (by norm_num)
    have hcl : (0.99422743 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb0 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.4579 : ℝ) * κ) - C0 * Real.arctan ((0 : ℝ) * κ) ≤ (2.02209 : ℝ) := by
      have p0 := potSm_piece (t := (0 : ℝ)) (t' := (0.4859 : ℝ)) (xl := (0.114482 : ℝ)) (xu := (0.114484 : ℝ))
        (V := (0.832006 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.4859 : ℝ)) (t' := (0.9719 : ℝ)) (xl := (0.075826 : ℝ)) (xu := (0.075827 : ℝ))
        (V := (0.685234 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p2 := potSm_piece (t := (0.9719 : ℝ)) (t' := (1.4579 : ℝ)) (xl := (0.040239 : ℝ)) (xu := (0.04024 : ℝ))
        (V := (0.50485 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0 : ℝ)) (y2 := (0.1075 : ℝ)) (w := (1.4579 : ℝ)) (ahi := (1.493655 : ℝ))
      (zr := (1.602 : ℝ)) (czl := (-0.03122 : ℝ)) (ρ := (0.3762 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hy0 (by norm_num) hb0 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.215 : ℝ) with hb1 | hb1
  · have hcu : Real.cos y ≤ (0.99422744 : ℝ) := potSm_cos_up (y1 := (0.1075 : ℝ)) (by norm_num) hb0.le hyπ (by norm_num)
    have hcl : (0.97697639 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb1 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.4713 : ℝ) * κ) - C0 * Real.arctan ((0.1075 : ℝ) * κ) ≤ (1.843249 : ℝ) := by
      have p0 := potSm_piece (t := (0.1075 : ℝ)) (t' := (0.7894 : ℝ)) (xl := (0.207999 : ℝ)) (xu := (0.208001 : ℝ))
        (V := (1.091204 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.7894 : ℝ)) (t' := (1.4713 : ℝ)) (xl := (0.092272 : ℝ)) (xu := (0.092273 : ℝ))
        (V := (0.752045 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.1075 : ℝ)) (y2 := (0.215 : ℝ)) (w := (1.4713 : ℝ)) (ahi := (1.457909 : ℝ))
      (zr := (1.673 : ℝ)) (czl := (-0.10204 : ℝ)) (ρ := (0.3796 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb0.le (by norm_num) hb1 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.2687 : ℝ) with hb2 | hb2
  · have hcu : Real.cos y ≤ (0.9769764 : ℝ) := potSm_cos_up (y1 := (0.215 : ℝ)) (by norm_num) hb1.le hyπ (by norm_num)
    have hcl : (0.96411683 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb2 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.519 : ℝ) * κ) - C0 * Real.arctan ((0.215 : ℝ) * κ) ≤ (1.69544 : ℝ) := by
      have p0 := potSm_piece (t := (0.215 : ℝ)) (t' := (0.867 : ℝ)) (xl := (0.173372 : ℝ)) (xu := (0.173374 : ℝ))
        (V := (1.006154 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.867 : ℝ)) (t' := (1.519 : ℝ)) (xl := (0.076771 : ℝ)) (xu := (0.076772 : ℝ))
        (V := (0.689286 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.215 : ℝ)) (y2 := (0.2687 : ℝ)) (w := (1.519 : ℝ)) (ahi := (1.363867 : ℝ))
      (zr := (1.633 : ℝ)) (czl := (-0.062181 : ℝ)) (ρ := (0.4092 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb1.le (by norm_num) hb2 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3225 : ℝ) with hb3 | hb3
  · have hcu : Real.cos y ≤ (0.96411684 : ℝ) := potSm_cos_up (y1 := (0.2687 : ℝ)) (by norm_num) hb2.le hyπ (by norm_num)
    have hcl : (0.94844603 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb3 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.5092 : ℝ) * κ) - C0 * Real.arctan ((0.2687 : ℝ) * κ) ≤ (1.594472 : ℝ) := by
      have p0 := potSm_piece (t := (0.2687 : ℝ)) (t' := (0.8889 : ℝ)) (xl := (0.149804 : ℝ)) (xu := (0.149805 : ℝ))
        (V := (0.941736 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.8889 : ℝ)) (t' := (1.5092 : ℝ)) (xl := (0.068488 : ℝ)) (xu := (0.068489 : ℝ))
        (V := (0.652736 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.2687 : ℝ)) (y2 := (0.3225 : ℝ)) (w := (1.5092 : ℝ)) (ahi := (1.304047 : ℝ))
      (zr := (1.627 : ℝ)) (czl := (-0.056192 : ℝ)) (ρ := (0.4285 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb2.le (by norm_num) hb3 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3493 : ℝ) with hb4 | hb4
  · have hcu : Real.cos y ≤ (0.94844604 : ℝ) := potSm_cos_up (y1 := (0.3225 : ℝ)) (by norm_num) hb3.le hyπ (by norm_num)
    have hcl : (0.9396125 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb4 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.531 : ℝ) * κ) - C0 * Real.arctan ((0.3225 : ℝ) * κ) ≤ (1.521082 : ℝ) := by
      have p0 := potSm_piece (t := (0.3225 : ℝ)) (t' := (0.9267 : ℝ)) (xl := (0.135039 : ℝ)) (xu := (0.13504 : ℝ))
        (V := (0.898049 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9267 : ℝ)) (t' := (1.531 : ℝ)) (xl := (0.062148 : ℝ)) (xu := (0.062149 : ℝ))
        (V := (0.623033 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3225 : ℝ)) (y2 := (0.3493 : ℝ)) (w := (1.531 : ℝ)) (ahi := (1.240563 : ℝ))
      (zr := (1.59 : ℝ)) (czl := (-0.019226 : ℝ)) (ρ := (0.4542 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb3.le (by norm_num) hb4 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3762 : ℝ) with hb5 | hb5
  · have hcu : Real.cos y ≤ (0.93961252 : ℝ) := potSm_cos_up (y1 := (0.3493 : ℝ)) (by norm_num) hb4.le hyπ (by norm_num)
    have hcl : (0.93006741 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb5 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.5259 : ℝ) * κ) - C0 * Real.arctan ((0.3493 : ℝ) * κ) ≤ (1.471715 : ℝ) := by
      have p0 := potSm_piece (t := (0.3493 : ℝ)) (t' := (0.9376 : ℝ)) (xl := (0.124975 : ℝ)) (xu := (0.124976 : ℝ))
        (V := (0.866546 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9376 : ℝ)) (t' := (1.5259 : ℝ)) (xl := (0.058499 : ℝ)) (xu := (0.058501 : ℝ))
        (V := (0.605169 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3493 : ℝ)) (y2 := (0.3762 : ℝ)) (w := (1.5259 : ℝ)) (ahi := (1.208593 : ℝ))
      (zr := (1.585 : ℝ)) (czl := (-0.014227 : ℝ)) (ρ := (0.4668 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb4.le (by norm_num) hb5 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4031 : ℝ) with hb6 | hb6
  · have hcu : Real.cos y ≤ (0.93006743 : ℝ) := potSm_cos_up (y1 := (0.3762 : ℝ)) (by norm_num) hb5.le hyπ (by norm_num)
    have hcl : (0.91984935 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb6 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.5214 : ℝ) * κ) - C0 * Real.arctan ((0.3762 : ℝ) * κ) ≤ (1.423053 : ℝ) := by
      have p0 := potSm_piece (t := (0.3762 : ℝ)) (t' := (0.9488 : ℝ)) (xl := (0.11553 : ℝ)) (xu := (0.115531 : ℝ))
        (V := (0.835538 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9488 : ℝ)) (t' := (1.5214 : ℝ)) (xl := (0.055014 : ℝ)) (xu := (0.055015 : ℝ))
        (V := (0.587515 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3762 : ℝ)) (y2 := (0.4031 : ℝ)) (w := (1.5214 : ℝ)) (ahi := (1.176702 : ℝ))
      (zr := (1.58 : ℝ)) (czl := (-0.009228 : ℝ)) (ρ := (0.48 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb5.le (by norm_num) hb6 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.4165 : ℝ) with hb7 | hb7
  · have hcu : Real.cos y ≤ (0.91984938 : ℝ) := potSm_cos_up (y1 := (0.4031 : ℝ)) (by norm_num) hb6.le hyπ (by norm_num)
    have hcl : (0.91451048 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb7 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.5329 : ℝ) * κ) - C0 * Real.arctan ((0.4031 : ℝ) * κ) ≤ (1.388145 : ℝ) := by
      have p0 := potSm_piece (t := (0.4031 : ℝ)) (t' := (0.968 : ℝ)) (xl := (0.109414 : ℝ)) (xu := (0.109415 : ℝ))
        (V := (0.814635 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.968 : ℝ)) (t' := (1.5329 : ℝ)) (xl := (0.052333 : ℝ)) (xu := (0.052334 : ℝ))
        (V := (0.57351 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.4031 : ℝ)) (y2 := (0.4165 : ℝ)) (w := (1.5329 : ℝ)) (ahi := (1.145265 : ℝ))
      (zr := (1.562 : ℝ)) (czl := (0.008769 : ℝ)) (ρ := (0.4953 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb6.le (by norm_num) hb7 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcu : Real.cos y ≤ (0.91451051 : ℝ) := potSm_cos_up (y1 := (0.4165 : ℝ)) (by norm_num) hb7.le hyπ (by norm_num)
  have hcl : (0.9092 : ℝ) ≤ Real.cos y := hclast
  have hS : C0 * Real.arctan ((1.5316 : ℝ) * κ) - C0 * Real.arctan ((0.4165 : ℝ) * κ) ≤ (1.365061 : ℝ) := by
    have p0 := potSm_piece (t := (0.4165 : ℝ)) (t' := (0.974 : ℝ)) (xl := (0.105235 : ℝ)) (xu := (0.105236 : ℝ))
      (V := (0.799943 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := potSm_piece (t := (0.974 : ℝ)) (t' := (1.5316 : ℝ)) (xl := (0.050762 : ℝ)) (xu := (0.050763 : ℝ))
      (V := (0.565118 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact potSm_box (y1 := (0.4165 : ℝ)) (y2 := (0.43 : ℝ)) (w := (1.5316 : ℝ)) (ahi := (1.129842 : ℝ))
    (zr := (1.56 : ℝ)) (czl := (0.010768 : ℝ)) (ρ := (0.5023 : ℝ))
    hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb7.le (by norm_num) hytop hcu hcl hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The inequality for `n = 10`: 9 boxes in `y`. -/
lemma potSm_n10 (N h r R K y κ C0 : ℝ) (hN : N = 10)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / N) (hr : r = (Real.sqrt 2 - 1) * h)
    (hR : R = 1 + r) (hK : K = r * (r + 2) / 2) (hC0κ : C0 * κ = K / (h * (h * r + K)))
    (hκ2 : κ ^ 2 = h * (3 / 10) / (h * r + K)) (hκ : 0 ≤ κ) (hC0 : 0 ≤ C0)
    (hL1 : C0 * κ * h ≤ 1) (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        C0 * (Real.arctan ((y + (h + K / (R - Real.cos y))) * κ) - Real.arctan (y * κ)) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  subst hN
  obtain ⟨hhl, hhu, hrl, hru⟩ := potSm_consts (hl := (0.368060373 : ℝ)) (hu := (0.368060554 : ℝ))
    (rl := (0.152455575 : ℝ)) (ru := (0.152455688 : ℝ)) (by norm_num) hh hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hKl, hKu, hLu, hul, huu⟩ := potSm_derived (Kl := (0.164076926 : ℝ)) (Ku := (0.164077057 : ℝ))
    (Lu := (2.024564581 : ℝ)) (ul := (0.501467464 : ℝ)) (uu := (0.501468167 : ℝ))
    hhl hhu hrl hru hK hC0κ hκ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK' : K = (R ^ 2 - 1) / 2 := by rw [hK, hR]; ring
  have harc := potSm_arc (s0 := (0.0841 : ℝ)) hR hK' hhl hhu hrl hru (by norm_num) (by norm_num)
    (Real.cos_le_one y) (Real.neg_one_le_cos y) hq (by norm_num) (by norm_num) (by norm_num)
  have hclast : (0.9159 : ℝ) ≤ Real.cos y := by linarith
  have hytop : y ≤ (0.414 : ℝ) := potSm_y_le hyπ hclast (by norm_num) (by norm_num)
  rcases le_or_gt y (0.1035 : ℝ) with hb0 | hb0
  · have hcu : Real.cos y ≤ (1 : ℝ) := potSm_cos_up (y1 := (0 : ℝ)) (by norm_num) hy0 hyπ (by norm_num)
    have hcl : (0.99464865 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb0 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.4077 : ℝ) * κ) - C0 * Real.arctan ((0 : ℝ) * κ) ≤ (2.240931 : ℝ) := by
      have p0 := potSm_piece (t := (0 : ℝ)) (t' := (0.4692 : ℝ)) (xl := (0.110397 : ℝ)) (xu := (0.110398 : ℝ))
        (V := (0.917118 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.4692 : ℝ)) (t' := (0.9384 : ℝ)) (xl := (0.074075 : ℝ)) (xu := (0.074076 : ℝ))
        (V := (0.759719 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p2 := potSm_piece (t := (0.9384 : ℝ)) (t' := (1.4077 : ℝ)) (xl := (0.039962 : ℝ)) (xu := (0.039963 : ℝ))
        (V := (0.564094 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0 : ℝ)) (y2 := (0.1035 : ℝ)) (w := (1.4077 : ℝ)) (ahi := (1.44429 : ℝ))
      (zr := (1.548 : ℝ)) (czl := (0.022765 : ℝ)) (ρ := (0.3554 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hy0 (by norm_num) hb0 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.207 : ℝ) with hb1 | hb1
  · have hcu : Real.cos y ≤ (0.99464866 : ℝ) := potSm_cos_up (y1 := (0.1035 : ℝ)) (by norm_num) hb0.le hyπ (by norm_num)
    have hcl : (0.97865189 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb1 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.4155 : ℝ) * κ) - C0 * Real.arctan ((0.1035 : ℝ) * κ) ≤ (2.039693 : ℝ) := by
      have p0 := potSm_piece (t := (0.1035 : ℝ)) (t' := (0.7595 : ℝ)) (xl := (0.199741 : ℝ)) (xu := (0.199742 : ℝ))
        (V := (1.201641 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.7595 : ℝ)) (t' := (1.4155 : ℝ)) (xl := (0.091097 : ℝ)) (xu := (0.091099 : ℝ))
        (V := (0.838052 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.1035 : ℝ)) (y2 := (0.207 : ℝ)) (w := (1.4155 : ℝ)) (ahi := (1.407794 : ℝ))
      (zr := (1.615 : ℝ)) (czl := (-0.044209 : ℝ)) (ρ := (0.3588 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb0.le (by norm_num) hb1 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.2587 : ℝ) with hb2 | hb2
  · have hcu : Real.cos y ≤ (0.9786519 : ℝ) := potSm_cos_up (y1 := (0.207 : ℝ)) (by norm_num) hb1.le hyπ (by norm_num)
    have hcl : (0.96672336 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb2 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.4584 : ℝ) * κ) - C0 * Real.arctan ((0.207 : ℝ) * κ) ≤ (1.875392 : ℝ) := by
      have p0 := potSm_piece (t := (0.207 : ℝ)) (t' := (0.8327 : ℝ)) (xl := (0.166328 : ℝ)) (xu := (0.166329 : ℝ))
        (V := (1.107125 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.8327 : ℝ)) (t' := (1.4584 : ℝ)) (xl := (0.075834 : ℝ)) (xu := (0.075836 : ℝ))
        (V := (0.768267 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.207 : ℝ)) (y2 := (0.2587 : ℝ)) (w := (1.4584 : ℝ)) (ahi := (1.312098 : ℝ))
      (zr := (1.571 : ℝ)) (czl := (-0.00023 : ℝ)) (ρ := (0.3889 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb1.le (by norm_num) hb2 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3105 : ℝ) with hb3 | hb3
  · have hcu : Real.cos y ≤ (0.96672337 : ℝ) := potSm_cos_up (y1 := (0.2587 : ℝ)) (by norm_num) hb2.le hyπ (by norm_num)
    have hcl : (0.95218091 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb3 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.446 : ℝ) * κ) - C0 * Real.arctan ((0.2587 : ℝ) * κ) ≤ (1.761295 : ℝ) := by
      have p0 := potSm_piece (t := (0.2587 : ℝ)) (t' := (0.8523 : ℝ)) (xl := (0.143264 : ℝ)) (xu := (0.143266 : ℝ))
        (V := (1.034494 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.8523 : ℝ)) (t' := (1.446 : ℝ)) (xl := (0.067516 : ℝ)) (xu := (0.067517 : ℝ))
        (V := (0.726801 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.2587 : ℝ)) (y2 := (0.3105 : ℝ)) (w := (1.446 : ℝ)) (ahi := (1.251468 : ℝ))
      (zr := (1.562 : ℝ)) (czl := (0.008769 : ℝ)) (ρ := (0.4087 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb2.le (by norm_num) hb3 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3363 : ℝ) with hb4 | hb4
  · have hcu : Real.cos y ≤ (0.95218093 : ℝ) := potSm_cos_up (y1 := (0.3105 : ℝ)) (by norm_num) hb3.le hyπ (by norm_num)
    have hcl : (0.9439821 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb4 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.4655 : ℝ) * κ) - C0 * Real.arctan ((0.3105 : ℝ) * κ) ≤ (1.679662 : ℝ) := by
      have p0 := potSm_piece (t := (0.3105 : ℝ)) (t' := (0.888 : ℝ)) (xl := (0.129079 : ℝ)) (xu := (0.129081 : ℝ))
        (V := (0.986108 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.888 : ℝ)) (t' := (1.4655 : ℝ)) (xl := (0.061237 : ℝ)) (xu := (0.061238 : ℝ))
        (V := (0.693554 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3105 : ℝ)) (y2 := (0.3363 : ℝ)) (w := (1.4655 : ℝ)) (ahi := (1.187321 : ℝ))
      (zr := (1.524 : ℝ)) (czl := (0.046745 : ℝ)) (ρ := (0.4349 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb3.le (by norm_num) hb4 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3622 : ℝ) with hb5 | hb5
  · have hcu : Real.cos y ≤ (0.94398212 : ℝ) := potSm_cos_up (y1 := (0.3363 : ℝ)) (by norm_num) hb4.le hyπ (by norm_num)
    have hcl : (0.93511954 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb5 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.4593 : ℝ) * κ) - C0 * Real.arctan ((0.3363 : ℝ) * κ) ≤ (1.623974 : ℝ) := by
      have p0 := potSm_piece (t := (0.3363 : ℝ)) (t' := (0.8978 : ℝ)) (xl := (0.119256 : ℝ)) (xu := (0.119258 : ℝ))
        (V := (0.950651 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.8978 : ℝ)) (t' := (1.4593 : ℝ)) (xl := (0.057583 : ℝ)) (xu := (0.057584 : ℝ))
        (V := (0.673323 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3363 : ℝ)) (y2 := (0.3622 : ℝ)) (w := (1.4593 : ℝ)) (ahi := (1.155102 : ℝ))
      (zr := (1.518 : ℝ)) (czl := (0.052736 : ℝ)) (ρ := (0.4478 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb4.le (by norm_num) hb5 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.3881 : ℝ) with hb6 | hb6
  · have hcu : Real.cos y ≤ (0.93511956 : ℝ) := potSm_cos_up (y1 := (0.3622 : ℝ)) (by norm_num) hb5.le hyπ (by norm_num)
    have hcl : (0.92562973 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb6 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.4536 : ℝ) * κ) - C0 * Real.arctan ((0.3622 : ℝ) * κ) ≤ (1.568969 : ℝ) := by
      have p0 := potSm_piece (t := (0.3622 : ℝ)) (t' := (0.9079 : ℝ)) (xl := (0.110045 : ℝ)) (xu := (0.110046 : ℝ))
        (V := (0.915752 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.9079 : ℝ)) (t' := (1.4536 : ℝ)) (xl := (0.054074 : ℝ)) (xu := (0.054075 : ℝ))
        (V := (0.653217 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3622 : ℝ)) (y2 := (0.3881 : ℝ)) (w := (1.4536 : ℝ)) (ahi := (1.123008 : ℝ))
      (zr := (1.512 : ℝ)) (czl := (0.058726 : ℝ)) (ρ := (0.4613 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb5.le (by norm_num) hb6 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt y (0.401 : ℝ) with hb7 | hb7
  · have hcu : Real.cos y ≤ (0.92562975 : ℝ) := potSm_cos_up (y1 := (0.3881 : ℝ)) (by norm_num) hb6.le hyπ (by norm_num)
    have hcl : (0.92067109 : ℝ) ≤ Real.cos y := potSm_cos_lo hy0 hb7 (by norm_num) (by norm_num)
    have hS : C0 * Real.arctan ((1.464 : ℝ) * κ) - C0 * Real.arctan ((0.3881 : ℝ) * κ) ≤ (1.530176 : ℝ) := by
      have p0 := potSm_piece (t := (0.3881 : ℝ)) (t' := (0.926 : ℝ)) (xl := (0.104164 : ℝ)) (xu := (0.104166 : ℝ))
        (V := (0.89255 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have p1 := potSm_piece (t := (0.926 : ℝ)) (t' := (1.464 : ℝ)) (xl := (0.051437 : ℝ)) (xu := (0.051438 : ℝ))
        (V := (0.637626 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact potSm_box (y1 := (0.3881 : ℝ)) (y2 := (0.401 : ℝ)) (w := (1.464 : ℝ)) (ahi := (1.091423 : ℝ))
      (zr := (1.493 : ℝ)) (czl := (0.077677 : ℝ)) (ρ := (0.4771 : ℝ))
      hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb6.le (by norm_num) hb7 hcu hcl hS
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcu : Real.cos y ≤ (0.92067112 : ℝ) := potSm_cos_up (y1 := (0.401 : ℝ)) (by norm_num) hb7.le hyπ (by norm_num)
  have hcl : (0.9159 : ℝ) ≤ Real.cos y := hclast
  have hS : C0 * Real.arctan ((1.4626 : ℝ) * κ) - C0 * Real.arctan ((0.401 : ℝ) * κ) ≤ (1.504583 : ℝ) := by
    have p0 := potSm_piece (t := (0.401 : ℝ)) (t' := (0.9318 : ℝ)) (xl := (0.100214 : ℝ)) (xu := (0.100215 : ℝ))
      (V := (0.87652 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := potSm_piece (t := (0.9318 : ℝ)) (t' := (1.4626 : ℝ)) (xl := (0.049855 : ℝ)) (xu := (0.049857 : ℝ))
      (V := (0.628063 : ℝ)) hκ hC0 hLu hul huu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact potSm_box (y1 := (0.401 : ℝ)) (y2 := (0.414 : ℝ)) (w := (1.4626 : ℝ)) (ahi := (1.075947 : ℝ))
    (zr := (1.49 : ℝ)) (czl := (0.080667 : ℝ)) (ρ := (0.4843 : ℝ))
    hhl hhu hrl hru hKl hKu hR hκ hC0 hL1 hb7.le (by norm_num) hytop hcu hcl hS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- **The elementary inequality** for `4 ≤ n ≤ 10`. -/
theorem pot_step_before_elementary_small (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 10) (h R K y : ℝ)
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
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2lo : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2hi : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi0 := Real.pi_pos
  have hh0 : 0 < h := by
    rw [hh]; apply div_pos _ hnpos; apply mul_pos _ hpi0; linarith
  have hr' : R - 1 = (Real.sqrt 2 - 1) * h := by
    rw [hR, hh]; field_simp; linear_combination (2 * Real.pi) * hs2sq
  have hr0 : 0 < R - 1 := by rw [hr']; apply mul_pos _ hh0; linarith
  have hKr : K = (R - 1) * ((R - 1) + 2) / 2 := by rw [hK]; ring
  have hK0 : 0 < K := by rw [hKr]; positivity
  have hE0 : 0 < h * (R - 1) + K := by positivity
  have hF0 : 0 < h * (3 / 10) := by positivity
  have hC0κ := potSm_coef_mul_slope h K (h * (R - 1) + K) (h * (3 / 10)) hE0 hF0
  have hκ2 : Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)) ^ 2 = h * (3 / 10) / (h * (R - 1) + K) :=
    Real.sq_sqrt (by positivity)
  have hC0 : 0 ≤ K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) := by positivity
  have hL1 : K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
      Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)) * h ≤ 1 := by
    rw [hC0κ, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [mul_pos hh0 hr0]
  have hRr : R = 1 + (R - 1) := by ring
  interval_cases n
  · exact potSm_n4 _ h (R - 1) R K y _ _ (by norm_num) hh hr' hRr hKr hC0κ hκ2
      (Real.sqrt_nonneg _) hC0 hL1 hy0 hyπ hq
  · exact potSm_n5 _ h (R - 1) R K y _ _ (by norm_num) hh hr' hRr hKr hC0κ hκ2
      (Real.sqrt_nonneg _) hC0 hL1 hy0 hyπ hq
  · exact potSm_n6 _ h (R - 1) R K y _ _ (by norm_num) hh hr' hRr hKr hC0κ hκ2
      (Real.sqrt_nonneg _) hC0 hL1 hy0 hyπ hq
  · exact potSm_n7 _ h (R - 1) R K y _ _ (by norm_num) hh hr' hRr hKr hC0κ hκ2
      (Real.sqrt_nonneg _) hC0 hL1 hy0 hyπ hq
  · exact potSm_n8 _ h (R - 1) R K y _ _ (by norm_num) hh hr' hRr hKr hC0κ hκ2
      (Real.sqrt_nonneg _) hC0 hL1 hy0 hyπ hq
  · exact potSm_n9 _ h (R - 1) R K y _ _ (by norm_num) hh hr' hRr hKr hC0κ hκ2
      (Real.sqrt_nonneg _) hC0 hL1 hy0 hyπ hq
  · exact potSm_n10 _ h (R - 1) R K y _ _ (by norm_num) hh hr' hRr hKr hC0κ hκ2
      (Real.sqrt_nonneg _) hC0 hL1 hy0 hyπ hq

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
