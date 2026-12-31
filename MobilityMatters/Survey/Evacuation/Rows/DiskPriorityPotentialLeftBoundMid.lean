module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases
public import MobilityMatters.Survey.Evacuation.Shared.PotlbCoefMulSlope
public import MobilityMatters.Survey.Evacuation.Shared.PotlgHrBounds
public import MobilityMatters.Survey.Evacuation.Shared.PotlgWBounds
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundTools
public import MobilityMatters.Survey.Evacuation.Shared.PotlgArctanPiece
public import MobilityMatters.Survey.Evacuation.Shared.DupPotlgArctanSubLe
public import MobilityMatters.Survey.Evacuation.Shared.DupPotlgArctanTotal

@[expose] public section

/-!
# The elementary inequality behind the potential step, `11 ≤ n ≤ 40`

Subtask of hub task 555 (`pot_step_before_elementary`, `DiskPriorityPotentialLeftBound.lean`):
the same inequality, for `11 ≤ n ≤ 40`. With `A(t) = h + K/(R - cos t)`, `z = y + A(y)`,
`E = h(R-1) + K`, `F = (3/10) h`, `κ = √(F/E)`: `1 ≤ A(y)/h - K/(h√(EF)) (arctan(κz) - arctan(κy))
+ log(A(z)/A(y))/2` for `h = 2(2-√2)π/n`, `R = 1 + 4(√2-1)π/n - h`, `K = (R²-1)/2`, `y ∈ [0, π]`,
`q(cos y) ≤ 0`. Numerical margin (left side minus 1, minimum over `y`, always at `y = ψ*`):
0.040 at n = 12, 0.052 at n = 16, 0.067 at n = 20, 0.18 at n = 40.

Proof (monotone box enclosure, exact rational certificates). Write `r = R - 1`; then
`h ∈ [hl, hu]`, `r ∈ [rl, ru]` from `3.141592 < π < 3.141593` and
`√2 ∈ (1.41421356, 1.41421357)` (`potMid_hr_bounds`), `F/E ∈ [μl, μu]`, `K/E ≤ λu`
(`potMid_mu_lam`). The arc ends before
`Y0(n)` (`potMid_arc`: `2q` is increasing in `s = 1 - cos y` and positive at `1 - T4(Y0)`,
`T4` the Taylor bound of `cos`). On a box `y ∈ [y1, y2]` (`potMid_box`): `A(y) ≥ aL`
(cos ≥ T6 at `y2`), `A(y) ≤ aU` (cos ≤ T4 at `y1`), `z ≤ zU = y2 + aU` and `A(z) ≥ bL`
(cos ≥ T6 at `zU`), so `log(A(z)/A(y)) ≥ log(bL/aU) ≥ ℓ` (`log_ge_artanh`); the `arctan`
difference is split at `y + aL/2` and `y + aL`: the part beyond `y + aL` is at most `κ(a - aL)`
(`arctan` is 1-Lipschitz), and the
two halves are bounded by the subtraction formula, monotonicity in `y ≥ y1` and the Taylor bound
`arctan_le_taylor9`, where `C0·κ = K/(hE)` removes the square roots. The check
`hu(1 - ℓ/2) ≤ aL - λu(T1 + T2)` is then rational (`norm_num`). The cases `n = 11, …, 40` use
7 boxes at `n ≤ 15` down to 4 at `n ≥ 31` (155 boxes); certificates generated in exact rational
arithmetic (rounded outward to 6 decimals).

Source: [Czyzowicz2018Priority] Thm 1 (p. 4), analysis pp. 5-13; the potential is the
formalisation's device (hub tasks 532/545/551/555), not a numbered formula of the paper.

| source | Lean name | status |
| --- | --- | --- |
| the inequality for `11 ≤ n ≤ 40` | `pot_step_before_elementary_mid` | PROVED (with the Tools lemmas) |
| end of the arc `q(cos y) ≤ 0` | `potMid_arc` | PROVED |
| one `y`-box | `potMid_box` | PROVED |
| the case `n = k` | `potMid_n11` … `potMid_n40` | PROVED |

The Tools lemmas used are `arctan_le_taylor9`, `arctan_sub_eq_of_nonneg`, `cos_le_taylor4`,
`cos_ge_taylor6` and `log_ge_artanh` (subtask of 555 in `DiskPriorityPotentialLeftBoundTools`).
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- `arctan` is `1`-Lipschitz on `[0, ∞)` (from the subtraction formula). -/
lemma potMid_arctan_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.arctan v - Real.arctan u ≤ v - u :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_arctan_sub_le hu huv

/-- One `arctan` piece over `[u, u + d]`, `u ≥ u₁ ≥ 0`, bounded by the Taylor polynomial at
`w = d / (1 + κ² u₁ (u₁ + d))`. -/
lemma potMid_arctan_piece (κ u u1 d : ℝ) (hκ : 0 ≤ κ) (hu1 : 0 ≤ u1) (hu : u1 ≤ u)
    (hd : 0 ≤ d) :
    Real.arctan ((u + d) * κ) - Real.arctan (u * κ) ≤
      κ * (d / (1 + κ ^ 2 * u1 * (u1 + d)) -
        κ ^ 2 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 3 / 3 +
        (κ ^ 2) ^ 2 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 5 / 5 -
        (κ ^ 2) ^ 3 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 7 / 7 +
        (κ ^ 2) ^ 4 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 9 / 9) :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_arctan_piece κ u u1 d hκ hu1 hu hd

/-- The Taylor polynomial `T(w, μ)` is bounded on a box (termwise). -/
lemma potMid_T_le {w μ wL wU μl μu : ℝ} (hw : wL ≤ w) (hw' : w ≤ wU) (hwL : 0 ≤ wL)
    (hμ : μl ≤ μ) (hμ' : μ ≤ μu) (hμl : 0 ≤ μl) :
    w - μ * w ^ 3 / 3 + μ ^ 2 * w ^ 5 / 5 - μ ^ 3 * w ^ 7 / 7 + μ ^ 4 * w ^ 9 / 9 ≤
      wU - μl * wL ^ 3 / 3 + μu ^ 2 * wU ^ 5 / 5 - μl ^ 3 * wL ^ 7 / 7 +
        μu ^ 4 * wU ^ 9 / 9 :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_T_le hw hw' hwL hμ hμ' hμl

/-- Bounds on `h` and `r = R - 1` from `π` and `√2`. -/
lemma potMid_hr_bounds (n : ℕ) (hn : 1 ≤ n) (h R : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h) :
    2 * (2 - 1.41421357) * 3.141592 / (n : ℝ) ≤ h ∧
      h ≤ 2 * (2 - 1.41421356) * 3.141593 / (n : ℝ) ∧
      (6 * 1.41421356 - 8) * 3.141592 / (n : ℝ) ≤ R - 1 ∧
      R - 1 ≤ (6 * 1.41421357 - 8) * 3.141593 / (n : ℝ) :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_hr_bounds n hn h R hh hR

/-- Bounds on `μ = F/E` and `λ = K/E`. -/
lemma potMid_mu_lam (h R K hl hu rl ru μl μu lu : ℝ) (hhl : hl ≤ h) (hhu : h ≤ hu)
    (hrl : rl ≤ R - 1) (hru : R - 1 ≤ ru) (hK : K = (R ^ 2 - 1) / 2) (hl0 : 0 < hl)
    (hrl0 : 0 < rl)
    (n1 : 0 ≤ μl) (n2 : μl * (ru * (ru + 2) / 2) ≤ hl * (3 / 10 - μl * ru))
    (n3 : 0 ≤ 3 / 10 - μl * ru) (n4 : hu * (3 / 10 - μu * rl) ≤ μu * (rl * (rl + 2) / 2))
    (n5 : 0 ≤ μu) (n6 : (ru + 2) / 2 * (1 - lu) ≤ lu * hl) (n7 : lu ≤ 1) (n8 : 0 ≤ lu) :
    μl ≤ h * (3 / 10) / (h * (R - 1) + K) ∧ h * (3 / 10) / (h * (R - 1) + K) ≤ μu ∧
      K / (h * (R - 1) + K) ≤ lu :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_mu_lam h R K hl hu rl ru μl μu lu hhl hhu hrl hru hK hl0 hrl0 n1 n2 n3 n4 n5 n6 n7 n8

/-- `C0 · κ = K/(hE)` (thin alias of
`MobilityMatters.Survey.Evacuation.Shared.potlb_coef_mul_slope`). -/
lemma potMid_coef_mul_slope (h K E F : ℝ) (hE : 0 < E) (hF : 0 < F) :
    K / (h * Real.sqrt (E * F)) * Real.sqrt (F / E) = K / (h * E) :=
  MobilityMatters.Survey.Evacuation.Shared.potlb_coef_mul_slope h K E F hE hF

/-- The arc `q(cos y) ≤ 0` ends before `Y0`: with `s0 ≤ 1 - (1 - Y0²/2 + Y0⁴/24)`,
`2q` at `1 - s0` is positive (interval bounds in `h`, `r`) and increasing in `s = 1 - cos y`. -/
lemma potMid_arc (h R K y hl rl ru Y0 s0 : ℝ) (hhl : hl ≤ h) (hrl : rl ≤ R - 1)
    (hru : R - 1 ≤ ru) (hK : K = (R ^ 2 - 1) / 2) (hl0 : 0 < hl) (hrl0 : 0 < rl)
    (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0)
    (hnum : 0 ≤ Y0 ∧ Y0 ≤ 3 ∧ 0 ≤ s0 ∧ s0 ≤ Y0 ^ 2 / 2 - Y0 ^ 4 / 24 ∧ s0 ≤ 1 ∧
      0 ≤ (2 * s0 - 2) * ru ^ 2 + 4 * s0 * rl + 2 * s0 ^ 2 * (3 - s0) ∧
      0 < hl * ((2 * s0 - 2) * ru ^ 2 + 4 * s0 * rl + 2 * s0 ^ 2 * (3 - s0)) +
        (-ru ^ 3 - 2 * ru ^ 2 + s0 * (rl ^ 3 + 3 * rl ^ 2 + 2 * rl))) :
    y ≤ Y0 :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_arc h R K y hl rl ru Y0 s0 hhl hrl hru hK hl0 hrl0 hyπ hq hnum

/-- Bounds on the step `a = A(y)` and on `A(y + a)` over a `y`-box (Taylor bounds for `cos`). -/
lemma potMid_A_bounds (h R K y hl hu rl ru y1 y2 aL aU zU bL : ℝ)
    (hhl : hl ≤ h) (hhu : h ≤ hu) (hrl : rl ≤ R - 1) (hru : R - 1 ≤ ru)
    (hK : K = (R ^ 2 - 1) / 2) (hl0 : 0 < hl) (hrl0 : 0 < rl) (hy1 : y1 ≤ y) (hy2 : y ≤ y2)
    (n0 : 0 ≤ y1)
    (n1 : aL ≤ hl + rl * (rl + 2) / 2 / (1 + ru - (1 - y2 ^ 2 / 2 + y2 ^ 4 / 24 - y2 ^ 6 / 720)))
    (n2 : 0 < 1 + rl - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24))
    (n3 : hu + ru * (ru + 2) / 2 / (1 + rl - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24)) ≤ aU)
    (n4 : y2 + aU ≤ zU) (n5 : zU ≤ 3.14)
    (n7 : bL ≤
      hl + rl * (rl + 2) / 2 / (1 + ru - (1 - zU ^ 2 / 2 + zU ^ 4 / 24 - zU ^ 6 / 720))) :
    aL ≤ h + K / (R - Real.cos y) ∧ h + K / (R - Real.cos y) ≤ aU ∧
      bL ≤ h + K / (R - Real.cos (y + (h + K / (R - Real.cos y)))) ∧ 0 < K ∧
      0 < h + K / (R - Real.cos y) := by
  have hr0 : 0 < R - 1 := by linarith
  have hKr : K = (R - 1) * ((R - 1) + 2) / 2 := by rw [hK]; ring
  have hK0 : 0 < K := by rw [hKr]; positivity
  have hKl : rl * (rl + 2) / 2 ≤ K := by
    rw [hKr]
    have := mul_le_mul hrl (by linarith : rl + 2 ≤ R - 1 + 2) (by linarith) hr0.le
    linarith
  have hKu : K ≤ ru * (ru + 2) / 2 := by
    rw [hKr]
    have := mul_le_mul hru (by linarith : R - 1 + 2 ≤ ru + 2) (by linarith) (by linarith)
    linarith
  have hru0 : 0 < ru := by linarith
  have hpi := Real.pi_gt_d2
  have hy0 : 0 ≤ y := n0.trans hy1
  have hKuDl : 0 ≤ ru * (ru + 2) / 2 / (1 + rl - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24)) := by
    apply div_nonneg _ n2.le; positivity
  have haU0 : 0 < aU := by linarith
  have hy2π : y2 ≤ Real.pi := by linarith
  have hyπ : y ≤ Real.pi := hy2.trans hy2π
  have hc2 : Real.cos y2 ≤ Real.cos y := Real.cos_le_cos_of_nonneg_of_le_pi hy0 hy2π hy2
  have hc1 : Real.cos y ≤ Real.cos y1 := Real.cos_le_cos_of_nonneg_of_le_pi n0 hyπ hy1
  have t6 := cos_ge_taylor6 y2
  have t4 := cos_le_taylor4 y1
  have hcle := Real.cos_le_one y
  have hD : 0 < R - Real.cos y := by linarith
  have ha_lo : aL ≤ h + K / (R - Real.cos y) := by
    have : rl * (rl + 2) / 2 / (1 + ru - (1 - y2 ^ 2 / 2 + y2 ^ 4 / 24 - y2 ^ 6 / 720)) ≤
        K / (R - Real.cos y) := div_le_div₀ hK0.le hKl hD (by linarith)
    linarith
  have ha_hi : h + K / (R - Real.cos y) ≤ aU := by
    have : K / (R - Real.cos y) ≤
        ru * (ru + 2) / 2 / (1 + rl - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24)) :=
      div_le_div₀ (by positivity) hKu n2 (by linarith)
    linarith
  have ha0 : 0 < h + K / (R - Real.cos y) := by
    have : 0 < K / (R - Real.cos y) := div_pos hK0 hD
    linarith
  refine ⟨ha_lo, ha_hi, ?_, hK0, ha0⟩
  set z := y + (h + K / (R - Real.cos y)) with hz
  have hz0 : 0 ≤ z := by linarith
  have hzU : z ≤ zU := by linarith
  have hcz : Real.cos zU ≤ Real.cos z :=
    Real.cos_le_cos_of_nonneg_of_le_pi hz0 (by linarith) hzU
  have t6z := cos_ge_taylor6 zU
  have hczle := Real.cos_le_one z
  have hDz : 0 < R - Real.cos z := by linarith
  have : rl * (rl + 2) / 2 / (1 + ru - (1 - zU ^ 2 / 2 + zU ^ 4 / 24 - zU ^ 6 / 720)) ≤
      K / (R - Real.cos z) := div_le_div₀ hK0.le hKl hDz (by linarith)
  linarith

/-- Enclosure of `w = d / (1 + μ u v)`. -/
lemma potMid_w_bounds (μ μl μu d u v wL wU : ℝ) (hμ1 : μl ≤ μ) (hμ2 : μ ≤ μu)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hμl : 0 ≤ μl) (hwL : 0 ≤ wL) (hwU : 0 ≤ wU)
    (n1 : wL * (1 + μu * u * v) ≤ d)
    (n2 : d ≤ wU * (1 + μl * u * v)) :
    wL ≤ d / (1 + μ * u * v) ∧ d / (1 + μ * u * v) ≤ wU :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_w_bounds μ μl μu d u v wL wU hμ1 hμ2 hu hv hμl hwL
    hwU n1 n2

/-- The `arctan` difference over `[y, y + a]`, `a ≥ aL`, split at `y + aL/2` and `y + aL`. -/
lemma potMid_arctan_total (κ y y1 a aL μl μu w1L w1U w2L w2U : ℝ) (hκ : 0 ≤ κ)
    (hμ1 : μl ≤ κ ^ 2) (hμ2 : κ ^ 2 ≤ μu) (n0 : 0 ≤ y1) (hy1 : y1 ≤ y) (naL : 0 ≤ aL)
    (ha : aL ≤ a) (nμ : 0 ≤ μl)
    (n11 : 0 ≤ w1L) (n12 : 0 ≤ w1U) (n11' : w1L * (1 + μu * y1 * (y1 + aL / 2)) ≤ aL / 2)
    (n12' : aL / 2 ≤ w1U * (1 + μl * y1 * (y1 + aL / 2)))
    (n14 : 0 ≤ w2L) (n15 : 0 ≤ w2U)
    (n14' : w2L * (1 + μu * (y1 + aL / 2) * (y1 + aL / 2 + aL / 2)) ≤ aL / 2)
    (n15' : aL / 2 ≤ w2U * (1 + μl * (y1 + aL / 2) * (y1 + aL / 2 + aL / 2))) :
    Real.arctan ((y + a) * κ) - Real.arctan (y * κ) ≤ κ * ((a - aL) + ((w1U - μl * w1L ^ 3 / 3 + μu
        ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^ 7 / 7 + μu ^ 4 * w1U ^ 9 / 9) + (w2U - μl * w2L ^ 3 / 3 +
        μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 * w2L ^ 7 / 7 + μu ^ 4 * w2U ^ 9 / 9))) :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_arctan_total κ y y1 a aL μl μu w1L w1U w2L w2U hκ
    hμ1 hμ2 n0 hy1 naL ha nμ n11 n12 n11' n12' n14 n15 n14' n15'

/-- **One `y`-box** `[y1, y2]` of the monotone enclosure: all side conditions are rational. -/
lemma potMid_box (h R K y hl hu rl ru μl μu lu y1 y2 aL aU zU bL l w1L w1U w2L w2U : ℝ)
    (hhl : hl ≤ h) (hhu : h ≤ hu) (hrl : rl ≤ R - 1) (hru : R - 1 ≤ ru)
    (hK : K = (R ^ 2 - 1) / 2) (hl0 : 0 < hl) (hrl0 : 0 < rl)
    (hμl : μl ≤ h * (3 / 10) / (h * (R - 1) + K))
    (hμu : h * (3 / 10) / (h * (R - 1) + K) ≤ μu)
    (hlu : K / (h * (R - 1) + K) ≤ lu)
    (hy1 : y1 ≤ y) (hy2 : y ≤ y2)
    (hnum : 0 ≤ y1 ∧ 0 ≤ μl ∧ 0 ≤ aL ∧
      aL ≤ hl + rl * (rl + 2) / 2 / (1 + ru - (1 - y2 ^ 2 / 2 + y2 ^ 4 / 24 - y2 ^ 6 / 720)) ∧
      0 < 1 + rl - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24) ∧
      hu + ru * (ru + 2) / 2 / (1 + rl - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24)) ≤ aU ∧
      y2 + aU ≤ zU ∧ zU ≤ 3.14 ∧ 0 < bL ∧
      bL ≤ hl + rl * (rl + 2) / 2 / (1 + ru - (1 - zU ^ 2 / 2 + zU ^ 4 / 24 - zU ^ 6 / 720)) ∧
      bL ≤ aU ∧
      l ≤ -2 * (((1 - bL / aU) / (1 + bL / aU)) + ((1 - bL / aU) / (1 + bL / aU)) ^ 3 / 3 + ((1 - bL
          / aU) / (1 + bL / aU)) ^ 5 / (5 * (1 - ((1 - bL / aU) / (1 + bL / aU)) ^ 2))) ∧
      0 ≤ w1L ∧ 0 ≤ w1U ∧ w1L * (1 + μu * y1 * (y1 + aL / 2)) ≤ aL / 2 ∧
      aL / 2 ≤ w1U * (1 + μl * y1 * (y1 + aL / 2)) ∧
      0 ≤ w2L ∧ 0 ≤ w2U ∧ w2L * (1 + μu * (y1 + aL / 2) * (y1 + aL / 2 + aL / 2)) ≤ aL / 2 ∧
      aL / 2 ≤ w2U * (1 + μl * (y1 + aL / 2) * (y1 + aL / 2 + aL / 2)) ∧
      0 ≤ (w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^ 7 / 7 + μu ^ 4 * w1U ^ 9 /
          9) + (w2U - μl * w2L ^ 3 / 3 + μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 * w2L ^ 7 / 7 + μu ^ 4 * w2U
          ^ 9 / 9) ∧ l ≤ 2 ∧
      hu * (1 - l / 2) ≤ aL - lu * ((w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^
          7 / 7 + μu ^ 4 * w1U ^ 9 / 9) + (w2U - μl * w2L ^ 3 / 3 + μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 *
          w2L ^ 7 / 7 + μu ^ 4 * w2U ^ 9 / 9))) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨n0, nμ, naL, n1, n2, n3, n4, n5, n6, n7, n8, n9, n11, n12, n11', n12', n14, n15, n14',
    n15', n16, n17, n18⟩ := hnum
  obtain ⟨ha_lo, ha_hi, hb_lo, hK0, ha0⟩ :=
    potMid_A_bounds h R K y hl hu rl ru y1 y2 aL aU zU bL hhl hhu hrl hru hK hl0 hrl0 hy1 hy2
      n0 n1 n2 n3 n4 n5 n7
  have hr0 : 0 < R - 1 := by linarith
  have hh0 : 0 < h := by linarith
  set a := h + K / (R - Real.cos y) with ha
  set b := h + K / (R - Real.cos (y + a)) with hb
  -- the log term
  have haU0 : 0 < aU := ha0.trans_le ha_hi
  have hx0 : 0 < bL / aU := div_pos n6 haU0
  have hx1 : bL / aU ≤ 1 := (div_le_one haU0).mpr n8
  have hlog1 := log_ge_artanh hx0 hx1
  have hxle : bL / aU ≤ b / a := div_le_div₀ (by linarith) hb_lo ha0 ha_hi
  have hlog : l ≤ Real.log (b / a) := by
    have := Real.log_le_log hx0 hxle
    linarith
  -- the arctan term
  set E := h * (R - 1) + K with hE
  set F := h * (3 / 10) with hF
  have hE0 : 0 < E := by rw [hE]; positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  set κ := Real.sqrt (F / E) with hκ
  set C0 := K / (h * Real.sqrt (E * F)) with hC0
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  have hC0κ : C0 * κ = K / (h * E) := potMid_coef_mul_slope h K E F hE0 hF0
  have hκsq : κ ^ 2 = F / E := Real.sq_sqrt (by positivity)
  have hμ1 : μl ≤ κ ^ 2 := by rw [hκsq]; exact hμl
  have hμ2 : κ ^ 2 ≤ μu := by rw [hκsq]; exact hμu
  have hdiff := potMid_arctan_total κ y y1 a aL μl μu w1L w1U w2L w2U hκ0 hμ1 hμ2 n0 hy1 naL
    ha_lo nμ n11 n12 n11' n12' n14 n15 n14' n15'
  set Tu := (w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^ 7 / 7 + μu ^ 4 * w1U ^ 9
      / 9) + (w2U - μl * w2L ^ 3 / 3 + μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 * w2L ^ 7 / 7 + μu ^ 4 * w2U ^
      9 / 9) with hTu
  -- assemble
  set lam := K / E with hlam
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one hE0, hE]; linarith [mul_pos hh0 hr0]
  have hCl : C0 * κ = lam / h := by rw [hC0κ, hlam]; field_simp
  have ht : C0 * (Real.arctan ((y + a) * κ) - Real.arctan (y * κ)) ≤
      lam / h * ((a - aL) + Tu) := by
    have := mul_le_mul_of_nonneg_left hdiff hC00
    calc _ ≤ _ := this
      _ = C0 * κ * ((a - aL) + Tu) := by ring
      _ = _ := by rw [hCl]
  have hmain : 1 - l / 2 ≤ a / h - lam / h * ((a - aL) + Tu) := by
    have e : a / h - lam / h * ((a - aL) + Tu) = (a - lam * ((a - aL) + Tu)) / h := by
      field_simp
    rw [e, le_div_iff₀ hh0]
    have q1 : h * (1 - l / 2) ≤ hu * (1 - l / 2) :=
      mul_le_mul_of_nonneg_right hhu (by linarith)
    have q2 : lam * Tu ≤ lu * Tu := mul_le_mul_of_nonneg_right hlu n16
    have q3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam) (by linarith : (0 : ℝ) ≤ a - aL)
    linarith
  linarith

/-- The case `n = 11`: 7 `y`-boxes on `[0, 0.399]`. -/
lemma potMid_n11 (h R K y : ℝ) (hhl : 0.3346003567 ≤ h) (hhu : h ≤ 0.334600469)
    (hrl : 0.1385960034 ≤ R - 1) (hru : R - 1 ≤ 0.1385960648) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.3346003567 0.334600469 0.1385960034 0.1385960648
      0.515894715 0.515895088 0.761663409
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.3346003567 0.1385960034 0.1385960648 0.399 0.07854446 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.08 with hb1 | hb1
  · exact potMid_box h R K y 0.3346003567 0.334600469 0.1385960034 0.1385960648 0.515894715
        0.515895088 0.761663409 0 0.08
      1.379778 1.403899 1.483899 0.475424 (-1.084063) 0.689889 0.689889 0.462678 0.462679
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.195 with hb2 | hb2
  · exact potMid_box h R K y 0.3346003567 0.334600469 0.1385960034 0.1385960648 0.515894715
        0.515895088 0.761663409 0.08 0.195
      1.275266 1.379781 1.574781 0.464203 (-1.090671) 0.61929 0.619291 0.424592 0.424594
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.27 with hb3 | hb3
  · exact potMid_box h R K y 0.3346003567 0.334600469 0.1385960034 0.1385960648 0.515894715
        0.515895088 0.761663409 0.195 0.27
      1.182306 1.275268 1.545268 0.467652 (-1.003948) 0.547827 0.547828 0.379285 0.379286
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.32 with hb4 | hb4
  · exact potMid_box h R K y 0.3346003567 0.334600469 0.1385960034 0.1385960648 0.515894715
        0.515895088 0.761663409 0.27 0.32
      1.117236 1.182311 1.502311 0.473002 (-0.916541) 0.500814 0.500815 0.350667 0.350668
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.355 with hb5 | hb5
  · exact potMid_box h R K y 0.3346003567 0.334600469 0.1385960034 0.1385960648 0.515894715
        0.515895088 0.761663409 0.32 0.355
      1.0721 1.117244 1.472244 0.476999 (-0.851359) 0.469674 0.469675 0.331961 0.331962
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  rcases le_total y 0.38 with hb6 | hb6
  · exact potMid_box h R K y 0.3346003567 0.334600469 0.1385960034 0.1385960648 0.515894715
        0.515895088 0.761663409 0.355 0.38
      1.040547 1.072112 1.452112 0.479799 (-0.804191) 0.448395 0.448396 0.319155 0.319156
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hb6 (by norm_num)
  exact potMid_box h R K y 0.3346003567 0.334600469 0.1385960034 0.1385960648 0.515894715
      0.515895088 0.761663409 0.38 0.399
      1.017092 1.040562 1.439562 0.481597 (-0.770538) 0.433103 0.433104 0.310009 0.31001
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb6 hY (by norm_num)

/-- The case `n = 12`: 7 `y`-boxes on `[0, 0.386]`. -/
lemma potMid_n12 (h R K y : ℝ) (hhl : 0.3067169936 ≤ h) (hhu : h ≤ 0.3067170966)
    (hrl : 0.1270463365 ≤ R - 1) (hru : R - 1 ≤ 0.1270463927) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.3067169936 0.3067170966 0.1270463365 0.1270463927
      0.528567009 0.528567393 0.776158227
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.3067169936 0.1270463365 0.1270463927 0.386 0.0735730079 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.07 with hb1 | hb1
  · exact potMid_box h R K y 0.3067169936 0.3067170966 0.1270463365 0.1270463927 0.528567009
        0.528567393 0.776158227 0 0.07
      1.350126 1.370241 1.440241 0.442198 (-1.132665) 0.675063 0.675063 0.455585 0.455586
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.185 with hb2 | hb2
  · exact potMid_box h R K y 0.3067169936 0.3067170966 0.1270463365 0.1270463927 0.528567009
        0.528567393 0.776158227 0.07 0.185
      1.24431 1.350128 1.535128 0.430435 (-1.144962) 0.606619 0.60662 0.420136 0.420137
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.26 with hb3 | hb3
  · exact potMid_box h R K y 0.3067169936 0.3067170966 0.1270463365 0.1270463927 0.528567009
        0.528567393 0.776158227 0.185 0.26
      1.147746 1.244312 1.504312 0.434036 (-1.054261) 0.534229 0.53423 0.373959 0.37396
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.31 with hb4 | hb4
  · exact potMid_box h R K y 0.3067169936 0.3067170966 0.1270463365 0.1270463927 0.528567009
        0.528567393 0.776158227 0.26 0.31
      1.080081 1.14775 1.45775 0.439871 (-0.959641) 0.486545 0.486546 0.344702 0.344703
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.345 with hb5 | hb5
  · exact potMid_box h R K y 0.3067169936 0.3067170966 0.1270463365 0.1270463927 0.528567009
        0.528567393 0.776158227 0.31 0.345
      1.033264 1.080088 1.425088 0.444273 (-0.888696) 0.455002 0.455003 0.325557 0.325558
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  rcases le_total y 0.37 with hb6 | hb6
  · exact potMid_box h R K y 0.3067169936 0.3067170966 0.1270463365 0.1270463927 0.528567009
        0.528567393 0.776158227 0.345 0.37
      1.000622 1.033275 1.403275 0.447365 (-0.83734) 0.433489 0.43349 0.312454 0.312455
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hb6 (by norm_num)
  exact potMid_box h R K y 0.3067169936 0.3067170966 0.1270463365 0.1270463927 0.528567009
      0.528567393 0.776158227 0.37 0.386
      0.980199 1.000637 1.386637 0.449809 (-0.799735) 0.41953 0.419531 0.303687 0.303688
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb6 hY (by norm_num)

/-- The case `n = 13`: 7 `y`-boxes on `[0, 0.375]`. -/
lemma potMid_n13 (h R K y : ℝ) (hhl : 0.2831233787 ≤ h) (hhu : h ≤ 0.2831234738)
    (hrl : 0.1172735414 ≤ R - 1) (hru : R - 1 ≤ 0.1172735933) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.2831233787 0.2831234738 0.1172735414 0.1172735933
      0.539786299 0.539786692 0.788991071
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.2831233787 0.1172735414 0.1172735933 0.375 0.0694885253 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.055 with hb1 | hb1
  · exact potMid_box h R K y 0.2831233787 0.2831234738 0.1172735414 0.1172735933 0.539786299
        0.539786692 0.788991071 0 0.055
      1.328283 1.341761 1.396761 0.414573 (-1.176642) 0.664141 0.664142 0.449904 0.449905
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.175 with hb2 | hb2
  · exact potMid_box h R K y 0.2831233787 0.2831234738 0.1172735414 0.1172735933 0.539786299
        0.539786692 0.788991071 0.055 0.175
      1.219772 1.328285 1.503285 0.401311 (-1.199344) 0.59808 0.598081 0.418443 0.418444
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.25 with hb3 | hb3
  · exact potMid_box h R K y 0.2831233787 0.2831234738 0.1172735414 0.1172735933 0.539786299
        0.539786692 0.788991071 0.175 0.25
      1.119933 1.219774 1.469774 0.405204 (-1.103447) 0.523613 0.523614 0.369924 0.369925
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.3 with hb4 | hb4
  · exact potMid_box h R K y 0.2831233787 0.2831234738 0.1172735414 0.1172735933 0.539786299
        0.539786692 0.788991071 0.25 0.3
      1.049779 1.119936 1.419936 0.411459 (-1.002068) 0.475198 0.475199 0.340028 0.340029
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.335 with hb5 | hb5
  · exact potMid_box h R K y 0.2831233787 0.2831234738 0.1172735414 0.1172735933 0.539786299
        0.539786692 0.788991071 0.3 0.335
      1.001321 1.049786 1.384786 0.416237 (-0.92553) 0.443197 0.443198 0.32044 0.320441
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  rcases le_total y 0.36 with hb6 | hb6
  · exact potMid_box h R K y 0.2831233787 0.2831234738 0.1172735414 0.1172735933 0.539786299
        0.539786692 0.788991071 0.335 0.36
      0.96761 1.001331 1.361331 0.419608 (-0.870057) 0.421409 0.42141 0.307035 0.307037
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hb6 (by norm_num)
  exact potMid_box h R K y 0.2831233787 0.2831234738 0.1172735414 0.1172735933 0.539786299
      0.539786692 0.788991071 0.36 0.375
      0.947859 0.967623 1.342623 0.422409 (-0.82908) 0.407838 0.407839 0.298308 0.298309
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb6 hY (by norm_num)

/-- The case `n = 14`: 7 `y`-boxes on `[0, 0.365]`. -/
lemma potMid_n14 (h R K y : ℝ) (hhl : 0.2629002803 ≤ h) (hhu : h ≤ 0.2629003685)
    (hrl : 0.1088968598 ≤ R - 1) (hru : R - 1 ≤ 0.1088969081) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.2629002803 0.2629003685 0.1088968598 0.1088969081
      0.549788936 0.549789339 0.800432283
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.2629002803 0.1088968598 0.1088969081 0.365 0.0658729624 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.035 with hb1 | hb1
  · exact potMid_box h R K y 0.2629002803 0.2629003685 0.1088968598 0.1088969081 0.549788936
        0.549789339 0.800432283 0 0.035
      1.311451 1.31735 1.35235 0.391563 (-1.215893) 0.655725 0.655726 0.445226 0.445227
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.165 with hb2 | hb2
  · exact potMid_box h R K y 0.2629002803 0.2629003685 0.1088968598 0.1088969081 0.549788936
        0.549789339 0.800432283 0.035 0.165
      1.20042 1.311453 1.476453 0.376002 (-1.252518) 0.592962 0.592963 0.419302 0.419303
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.24 with hb3 | hb3
  · exact potMid_box h R K y 0.2629002803 0.2629003685 0.1088968598 0.1088969081 0.549788936
        0.549789339 0.800432283 0.165 0.24
      1.097641 1.200422 1.440422 0.380148 (-1.151742) 0.515443 0.515444 0.366975 0.366976
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.29 with hb4 | hb4
  · exact potMid_box h R K y 0.2629002803 0.2629003685 0.1088968598 0.1088969081 0.549788936
        0.549789339 0.800432283 0.24 0.29
      1.025089 1.097644 1.387644 0.386755 (-1.044115) 0.466247 0.466248 0.336443 0.336444
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.325 with hb5 | hb5
  · exact potMid_box h R K y 0.2629002803 0.2629003685 0.1088968598 0.1088969081 0.549788936
        0.549789339 0.800432283 0.29 0.325
      0.975017 1.025095 1.350095 0.391881 (-0.962156) 0.433739 0.43374 0.316409 0.31641
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  rcases le_total y 0.35 with hb6 | hb6
  · exact potMid_box h R K y 0.2629002803 0.2629003685 0.1088968598 0.1088969081 0.549788936
        0.549789339 0.800432283 0.325 0.35
      0.940243 0.975025 1.325025 0.39552 (-0.902636) 0.411638 0.411639 0.302698 0.302699
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hb6 (by norm_num)
  exact potMid_box h R K y 0.2629002803 0.2629003685 0.1088968598 0.1088969081 0.549788936
      0.549789339 0.800432283 0.35 0.365
      0.919901 0.940255 1.305255 0.398521 (-0.858659) 0.39793 0.397931 0.293806 0.293807
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb6 hY (by norm_num)

/-- The case `n = 15`: 7 `y`-boxes on `[0, 0.355]`. -/
lemma potMid_n15 (h R K y : ℝ) (hhl : 0.2453735949 ≤ h) (hhu : h ≤ 0.2453736773)
    (hrl : 0.1016370692 ≤ R - 1) (hru : R - 1 ≤ 0.1016371142) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.2453735949 0.2453736773 0.1016370692 0.1016371142
      0.558762648 0.558763058 0.81069659
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.2453735949 0.1016370692 0.1016371142 0.355 0.0623507374 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.01 with hb1 | hb1
  · exact potMid_box h R K y 0.2453735949 0.2453736773 0.1016370692 0.1016371142 0.558762648
        0.558763058 0.81069659 0 0.01
      1.295674 1.296193 1.306193 0.372471 (-1.250211) 0.647837 0.647837 0.441 0.441001
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.15 with hb2 | hb2
  · exact potMid_box h R K y 0.2453735949 0.2453736773 0.1016370692 0.1016371142 0.558762648
        0.558763058 0.81069659 0.01 0.15
      1.191646 1.295677 1.445677 0.354655 (-1.299723) 0.593812 0.593813 0.423539 0.42354
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.23 with hb3 | hb3
  · exact potMid_box h R K y 0.2453735949 0.2453736773 0.1016370692 0.1016371142 0.558762648
        0.558763058 0.81069659 0.15 0.23
      1.079956 1.191648 1.421648 0.35739 (-1.206801) 0.510458 0.510459 0.366287 0.366288
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.28 with hb4 | hb4
  · exact potMid_box h R K y 0.2453735949 0.2453736773 0.1016370692 0.1016371142 0.558762648
        0.558763058 0.81069659 0.23 0.28
      1.005089 1.079959 1.359959 0.36502 (-1.086003) 0.459304 0.459305 0.333795 0.333796
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.315 with hb5 | hb5
  · exact potMid_box h R K y 0.2453735949 0.2453736773 0.1016370692 0.1016371142 0.558762648
        0.558763058 0.81069659 0.28 0.315
      0.953419 1.005094 1.320094 0.370467 (-0.998807) 0.426246 0.426247 0.313312 0.313313
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  rcases le_total y 0.34 with hb6 | hb6
  · exact potMid_box h R K y 0.2453735949 0.2453736773 0.1016370692 0.1016371142 0.558762648
        0.558763058 0.81069659 0.315 0.34
      0.917581 0.953427 1.293427 0.374361 (-0.935317) 0.403795 0.403796 0.29929 0.299291
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hb6 (by norm_num)
  exact potMid_box h R K y 0.2453735949 0.2453736773 0.1016370692 0.1016371142 0.558762648
      0.558763058 0.81069659 0.34 0.355
      0.896643 0.917592 1.272592 0.377554 (-0.888376) 0.389924 0.389925 0.290227 0.290228
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb6 hY (by norm_num)

/-- The case `n = 16`: 6 `y`-boxes on `[0, 0.347]`. -/
lemma potMid_n16 (h R K y : ℝ) (hhl : 0.2300377452 ≤ h) (hhu : h ≤ 0.2300378225)
    (hrl : 0.0952847523 ≤ R - 1) (hru : R - 1 ≤ 0.0952847946) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.2300377452 0.2300378225 0.0952847523 0.0952847946
      0.566858429 0.566858848 0.819956704
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.2300377452 0.0952847523 0.0952847946 0.347 0.059600403 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.13 with hb1 | hb1
  · exact potMid_box h R K y 0.2300377452 0.2300378225 0.0952847523 0.0952847946 0.566858429
        0.566858848 0.819956704 0 0.13
      1.192451 1.277681 1.407681 0.337 (-1.337614) 0.596225 0.596226 0.424958 0.424959
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.215 with hb2 | hb2
  · exact potMid_box h R K y 0.2300377452 0.2300378225 0.0952847523 0.0952847946 0.566858429
        0.566858848 0.819956704 0.13 0.215
      1.073801 1.192453 1.407453 0.337025 (-1.267079) 0.51175 0.511751 0.368982 0.368983
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.27 with hb3 | hb3
  · exact potMid_box h R K y 0.2300377452 0.2300378225 0.0952847523 0.0952847946 0.566858429
        0.566858848 0.819956704 0.215 0.27
      0.989078 1.073804 1.343804 0.344713 (-1.137983) 0.455177 0.455178 0.333182 0.333183
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.305 with hb4 | hb4
  · exact potMid_box h R K y 0.2300377452 0.2300378225 0.0952847523 0.0952847946 0.566858429
        0.566858848 0.819956704 0.27 0.305
      0.93582 0.989082 1.294082 0.351437 (-1.035681) 0.420427 0.420428 0.311031 0.311032
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.33 with hb5 | hb5
  · exact potMid_box h R K y 0.2300377452 0.2300378225 0.0952847523 0.0952847946 0.566858429
        0.566858848 0.819956704 0.305 0.33
      0.898911 0.935827 1.265827 0.355574 (-0.968295) 0.397593 0.397594 0.296694 0.296695
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  exact potMid_box h R K y 0.2300377452 0.2300378225 0.0952847523 0.0952847946 0.566858429
      0.566858848 0.819956704 0.33 0.347
      0.874533 0.898921 1.245921 0.358638 (-0.919305) 0.382383 0.382384 0.286941 0.286942
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hY (by norm_num)

/-- The case `n = 17`: 6 `y`-boxes on `[0, 0.339]`. -/
lemma potMid_n17 (h R K y : ℝ) (hhl : 0.2165061131 ≤ h) (hhu : h ≤ 0.2165061859)
    (hrl : 0.0896797669 ≤ R - 1) (hru : R - 1 ≤ 0.0896798066) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.2165061131 0.2165061859 0.0896797669 0.0896798066
      0.57419911 0.574199534 0.828353117
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.2165061131 0.0896797669 0.0896798066 0.339 0.0569102151 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.095 with hb1 | hb1
  · exact potMid_box h R K y 0.2165061131 0.2165061859 0.0896797669 0.0896798066 0.57419911
        0.574199534 0.828353117 0 0.095
      1.211325 1.261347 1.356347 0.32333 (-1.366872) 0.605662 0.605663 0.426143 0.426144
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.195 with hb2 | hb2
  · exact potMid_box h R K y 0.2165061131 0.2165061859 0.0896797669 0.0896798066 0.57419911
        0.574199534 0.828353117 0.095 0.195
      1.079059 1.211327 1.406327 0.317659 (-1.343526) 0.521479 0.52148 0.377884 0.377885
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.255 with hb3 | hb3
  · exact potMid_box h R K y 0.2165061131 0.2165061859 0.0896797669 0.0896798066 0.57419911
        0.574199534 0.828353117 0.195 0.255
      0.984443 1.079061 1.334061 0.326047 (-1.19924) 0.457052 0.457053 0.335893 0.335894
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.295 with hb4 | hb4
  · exact potMid_box h R K y 0.2165061131 0.2165061859 0.0896797669 0.0896798066 0.57419911
        0.574199534 0.828353117 0.255 0.295
      0.921673 0.984447 1.279447 0.333251 (-1.084449) 0.417117 0.417118 0.310609 0.31061
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.32 with hb5 | hb5
  · exact potMid_box h R K y 0.2165061131 0.2165061859 0.0896797669 0.0896798066 0.57419911
        0.574199534 0.828353117 0.295 0.32
      0.883681 0.921679 1.241679 0.338733 (-1.001734) 0.392812 0.392813 0.294817 0.294818
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  exact potMid_box h R K y 0.2165061131 0.2165061859 0.0896797669 0.0896798066 0.57419911
      0.574199534 0.828353117 0.32 0.339
      0.855701 0.883689 1.222689 0.34166 (-0.950819) 0.376161 0.376162 0.284311 0.284312
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hY (by norm_num)

/-- The case `n = 18`: 6 `y`-boxes on `[0, 0.332]`. -/
lemma potMid_n18 (h R K y : ℝ) (hhl : 0.2044779957 ≤ h) (hhu : h ≤ 0.2044780644)
    (hrl : 0.0846975576 ≤ R - 1) (hru : R - 1 ≤ 0.0846975952) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.2044779957 0.2044780644 0.0846975576 0.0846975952
      0.580885623 0.580886054 0.836001282
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.2044779957 0.0846975576 0.0846975952 0.332 0.0546057779 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.09 with hb1 | hb1
  · exact potMid_box h R K y 0.2044779957 0.2044780644 0.0846975576 0.0846975952 0.580885623
        0.580886054 0.836001282 0 0.09
      1.199289 1.246828 1.336828 0.307963 (-1.405045) 0.599644 0.599645 0.422957 0.422958
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.19 with hb2 | hb2
  · exact potMid_box h R K y 0.2044779957 0.2044780644 0.0846975576 0.0846975952 0.580885623
        0.580886054 0.836001282 0.09 0.19
      1.064167 1.199291 1.389291 0.302081 (-1.384881) 0.515323 0.515324 0.375481 0.375482
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.25 with hb3 | hb3
  · exact potMid_box h R K y 0.2044779957 0.2044780644 0.0846975576 0.0846975952 0.580885623
        0.580886054 0.836001282 0.19 0.25
      0.966962 1.064169 1.314169 0.310704 (-1.234037) 0.450029 0.45003 0.332833 0.332834
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.29 with hb4 | hb4
  · exact potMid_box h R K y 0.2044779957 0.2044780644 0.0846975576 0.0846975952 0.580885623
        0.580886054 0.836001282 0.25 0.29
      0.902633 0.966966 1.256966 0.318225 (-1.112903) 0.4096 0.409601 0.307108 0.307109
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.315 with hb5 | hb5
  · exact potMid_box h R K y 0.2044779957 0.2044780644 0.0846975576 0.0846975952 0.580885623
        0.580886054 0.836001282 0.29 0.315
      0.863802 0.902639 1.217639 0.32395 (-1.025609) 0.385072 0.385073 0.29107 0.291071
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  exact potMid_box h R K y 0.2044779957 0.2044780644 0.0846975576 0.0846975952 0.580885623
      0.580886054 0.836001282 0.315 0.332
      0.838225 0.863811 1.195811 0.327344 (-0.970952) 0.369481 0.369482 0.280948 0.280949
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hY (by norm_num)

/-- The case `n = 19`: 6 `y`-boxes on `[0, 0.325]`. -/
lemma potMid_n19 (h R K y : ℝ) (hhl : 0.193715996 ≤ h) (hhu : h ≤ 0.193716061)
    (hrl : 0.0802397914 ≤ R - 1) (hru : R - 1 ≤ 0.080239827) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.193715996 0.193716061 0.0802397914 0.080239827
      0.587001686 0.587002122 0.842996955
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.193715996 0.0802397914 0.080239827 0.325 0.0523476399 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.035 with hb1 | hb1
  · exact potMid_box h R K y 0.193715996 0.193716061 0.0802397914 0.080239827 0.587001686
        0.587002122 0.842996955 0 0.035
      1.225956 1.233837 1.268837 0.300303 (-1.420221) 0.612978 0.612978 0.425347 0.425348
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.16 with hb2 | hb2
  · exact potMid_box h R K y 0.193715996 0.193716061 0.0802397914 0.080239827 0.587001686
        0.587002122 0.842996955 0.035 0.16
      1.091003 1.225958 1.385958 0.28678 (-1.461268) 0.539072 0.539073 0.394236 0.394237
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.23 with hb3 | hb3
  · exact potMid_box h R K y 0.193715996 0.193716061 0.0802397914 0.080239827 0.587001686
        0.587002122 0.842996955 0.16 0.23
      0.976828 1.091005 1.321005 0.293875 (-1.316118) 0.460377 0.460378 0.340904 0.340905
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.275 with hb4 | hb4
  · exact potMid_box h R K y 0.193715996 0.193716061 0.0802397914 0.080239827 0.587001686
        0.587002122 0.842996955 0.23 0.275
      0.902108 0.976831 1.251831 0.302556 (-1.174171) 0.413072 0.413073 0.310516 0.310517
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.305 with hb5 | hb5
  · exact potMid_box h R K y 0.193715996 0.193716061 0.0802397914 0.080239827 0.587001686
        0.587002122 0.842996955 0.275 0.305
      0.85403 0.902113 1.207113 0.30889 (-1.072933) 0.383549 0.38355 0.291426 0.291428
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  exact potMid_box h R K y 0.193715996 0.193716061 0.0802397914 0.080239827 0.587001686 0.587002122
      0.842996955 0.305 0.325
      0.823171 0.854037 1.179037 0.313196 (-1.003906) 0.364785 0.364786 0.279126 0.279127
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hY (by norm_num)

/-- The case `n = 20`: 6 `y`-boxes on `[0, 0.319]`. -/
lemma potMid_n20 (h R K y : ℝ) (hhl : 0.1840301962 ≤ h) (hhu : h ≤ 0.184030258)
    (hrl : 0.0762278019 ≤ R - 1) (hru : R - 1 ≤ 0.0762278357) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1840301962 0.184030258 0.0762278019 0.0762278357
      0.592617311 0.592617752 0.849420217
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1840301962 0.0762278019 0.0762278357 0.319 0.0504490291 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.025 with hb1 | hb1
  · exact potMid_box h R K y 0.1840301962 0.184030258 0.0762278019 0.0762278357 0.592617311
        0.592617752 0.849420217 0 0.025
      1.217905 1.222145 1.247145 0.28838 (-1.452271) 0.608952 0.608953 0.423026 0.423027
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.155 with hb2 | hb2
  · exact potMid_box h R K y 0.1840301962 0.184030258 0.0762278019 0.0762278357 0.592617311
        0.592617752 0.849420217 0.025 0.155
      1.081065 1.217907 1.372907 0.27396 (-1.501978) 0.536041 0.536042 0.39435 0.394351
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.225 with hb3 | hb3
  · exact potMid_box h R K y 0.1840301962 0.184030258 0.0762278019 0.0762278357 0.592617311
        0.592617752 0.849420217 0.155 0.225
      0.964176 1.081067 1.306067 0.281151 (-1.35205) 0.455435 0.455436 0.338891 0.338892
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.27 with hb4 | hb4
  · exact potMid_box h R K y 0.1840301962 0.184030258 0.0762278019 0.0762278357 0.592617311
        0.592617752 0.849420217 0.225 0.27
      0.887705 0.964179 1.234179 0.290097 (-1.203554) 0.407509 0.40751 0.308006 0.308007
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  rcases le_total y 0.3 with hb5 | hb5
  · exact potMid_box h R K y 0.1840301962 0.184030258 0.0762278019 0.0762278357 0.592617311
        0.592617752 0.849420217 0.27 0.3
      0.83861 0.88771 1.18771 0.296668 (-1.097398) 0.377652 0.377653 0.288606 0.288607
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hb5 (by norm_num)
  exact potMid_box h R K y 0.1840301962 0.184030258 0.0762278019 0.0762278357 0.592617311
      0.592617752 0.849420217 0.3 0.319
      0.808708 0.838617 1.157617 0.301302 (-1.024511) 0.359354 0.359355 0.276426 0.276427
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb5 hY (by norm_num)

/-- The case `n = 21`: 5 `y`-boxes on `[0, 0.313]`. -/
lemma potMid_n21 (h R K y : ℝ) (hhl : 0.1752668535 ≤ h) (hhu : h ≤ 0.1752669124)
    (hrl : 0.0725979065 ≤ R - 1) (hru : R - 1 ≤ 0.0725979387) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1752668535 0.1752669124 0.0725979065 0.0725979387
      0.597791507 0.597791953 0.855338563
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1752668535 0.0725979065 0.0725979387 0.313 0.0485845864 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.145 with hb1 | hb1
  · exact potMid_box h R K y 0.1752668535 0.1752669124 0.0725979065 0.0725979387 0.597791507
        0.597791953 0.855338563 0 0.145
      1.080686 1.211567 1.356567 0.262718 (-1.540333) 0.540343 0.540343 0.400528 0.400529
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.22 with hb2 | hb2
  · exact potMid_box h R K y 0.1752668535 0.1752669124 0.0725979065 0.0725979387 0.597791507
        0.597791953 0.855338563 0.145 0.22
      0.953268 1.080688 1.300688 0.268612 (-1.398562) 0.452264 0.452265 0.338488 0.338489
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.265 with hb3 | hb3
  · exact potMid_box h R K y 0.1752668535 0.1752669124 0.0725979065 0.0725979387 0.597791507
        0.597791953 0.855338563 0.22 0.265
      0.875074 0.953271 1.218271 0.278687 (-1.232718) 0.402712 0.402713 0.305875 0.305876
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.295 with hb4 | hb4
  · exact potMid_box h R K y 0.1752668535 0.1752669124 0.0725979065 0.0725979387 0.597791507
        0.597791953 0.855338563 0.265 0.295
      0.824972 0.875079 1.170079 0.285481 (-1.121716) 0.372507 0.372508 0.286163 0.286164
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1752668535 0.1752669124 0.0725979065 0.0725979387 0.597791507
      0.597791953 0.855338563 0.295 0.313
      0.796085 0.824978 1.137978 0.290436 (-1.044964) 0.354692 0.354693 0.274128 0.274129
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 22`: 5 `y`-boxes on `[0, 0.307]`. -/
lemma potMid_n22 (h R K y : ℝ) (hhl : 0.1673001783 ≤ h) (hhu : h ≤ 0.1673002345)
    (hrl : 0.0692980017 ≤ R - 1) (hru : R - 1 ≤ 0.0692980324) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1673001783 0.1673002345 0.0692980017 0.0692980324
      0.602574354 0.602574804 0.860809277
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1673001783 0.0692980017 0.0692980324 0.307 0.0467543802 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.125 with hb1 | hb1
  · exact potMid_box h R K y 0.1673001783 0.1673002345 0.0692980017 0.0692980324 0.602574354
        0.602574804 0.860809277 0 0.125
      1.097245 1.20195 1.32695 0.253883 (-1.567902) 0.548622 0.548623 0.402589 0.40259
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.205 with hb2 | hb2
  · exact potMid_box h R K y 0.1673001783 0.1673002345 0.0692980017 0.0692980324 0.602574354
        0.602574804 0.860809277 0.125 0.205
      0.961864 1.097247 1.302247 0.256459 (-1.462127) 0.45994 0.459941 0.344301 0.344302
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.255 with hb3 | hb3
  · exact potMid_box h R K y 0.1673001783 0.1673002345 0.0692980017 0.0692980324 0.602574354
        0.602574804 0.860809277 0.205 0.255
      0.872758 0.961866 1.216866 0.266492 (-1.28737) 0.404343 0.404344 0.308061 0.308062
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.285 with hb4 | hb4
  · exact potMid_box h R K y 0.1673001783 0.1673002345 0.0692980017 0.0692980324 0.602574354
        0.602574804 0.860809277 0.255 0.285
      0.821272 0.872763 1.157763 0.274636 (-1.15816) 0.372533 0.372534 0.286819 0.28682
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1673001783 0.1673002345 0.0692980017 0.0692980324 0.602574354
      0.602574804 0.860809277 0.285 0.307
      0.78511 0.821278 1.128278 0.279129 (-1.080422) 0.351638 0.351639 0.273195 0.273196
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 23`: 5 `y`-boxes on `[0, 0.302]`. -/
lemma potMid_n23 (h R K y : ℝ) (hhl : 0.1600262575 ≤ h) (hhu : h ≤ 0.1600263113)
    (hrl : 0.0662850451 ≤ R - 1) (hru : R - 1 ≤ 0.0662850745) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1600262575 0.1600263113 0.0662850451 0.0662850745
      0.607008633 0.607009087 0.865881292
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1600262575 0.0662850451 0.0662850745 0.302 0.0452554095 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.115 with hb1 | hb1
  · exact potMid_box h R K y 0.1600262575 0.1600263113 0.0662850451 0.0662850745 0.607008633
        0.607009087 0.865881292 0 0.115
      1.099546 1.19317 1.30817 0.244899 (-1.598192) 0.549773 0.549773 0.402193 0.402194
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.2 with hb2 | hb2
  · exact potMid_box h R K y 0.1600262575 0.1600263113 0.0662850451 0.0662850745 0.607008633
        0.607009087 0.865881292 0.115 0.2
      0.954309 1.099548 1.299548 0.245784 (-1.508545) 0.458213 0.458214 0.344676 0.344677
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.25 with hb3 | hb3
  · exact potMid_box h R K y 0.1600262575 0.1600263113 0.0662850451 0.0662850745 0.607008633
        0.607009087 0.865881292 0.2 0.25
      0.863323 0.954311 1.204311 0.256744 (-1.317354) 0.400917 0.400918 0.306642 0.306643
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.28 with hb4 | hb4
  · exact potMid_box h R K y 0.1600262575 0.1600263113 0.0662850451 0.0662850745 0.607008633
        0.607009087 0.865881292 0.25 0.28
      0.810811 0.863327 1.143327 0.265094 (-1.182938) 0.368731 0.368732 0.285089 0.28509
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1600262575 0.1600263113 0.0662850451 0.0662850745 0.607008633
      0.607009087 0.865881292 0.28 0.302
      0.773984 0.810817 1.112817 0.269736 (-1.102004) 0.347588 0.347589 0.271244 0.271245
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 24`: 5 `y`-boxes on `[0, 0.297]`. -/
lemma potMid_n24 (h R K y : ℝ) (hhl : 0.1533584968 ≤ h) (hhu : h ≤ 0.1533585483)
    (hrl : 0.0635231682 ≤ R - 1) (hru : R - 1 ≤ 0.0635231964) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1533584968 0.1533585483 0.0635231682 0.0635231964
      0.61113111 0.611131568 0.870596662
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1533584968 0.0635231682 0.0635231964 0.297 0.0437802988 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.11 with hb1 | hb1
  · exact potMid_box h R K y 0.1533584968 0.1533585483 0.0635231682 0.0635231964 0.61113111
        0.611131568 0.870596662 0 0.11
      1.095481 1.185121 1.295121 0.236162 (-1.629555) 0.54774 0.547741 0.400775 0.400776
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.195 with hb2 | hb2
  · exact potMid_box h R K y 0.1533584968 0.1533585483 0.0635231682 0.0635231964 0.61113111
        0.611131568 0.870596662 0.11 0.195
      0.948027 1.095483 1.290483 0.236632 (-1.544377) 0.456106 0.456107 0.344081 0.344082
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.245 with hb3 | hb3
  · exact potMid_box h R K y 0.1533584968 0.1533585483 0.0635231682 0.0635231964 0.61113111
        0.611131568 0.870596662 0.195 0.245
      0.855185 0.94803 1.19303 0.247691 (-1.347328) 0.398058 0.398059 0.305514 0.305515
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.275 with hb4 | hb4
  · exact potMid_box h R K y 0.1533584968 0.1533585483 0.0635231682 0.0635231964 0.61113111
        0.611131568 0.870596662 0.245 0.275
      0.801647 0.855189 1.130189 0.256232 (-1.207789) 0.365482 0.365483 0.283649 0.28365
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1533584968 0.1533585483 0.0635231682 0.0635231964 0.61113111
      0.611131568 0.870596662 0.275 0.297
      0.764151 0.801653 1.098653 0.261017 (-1.123686) 0.344079 0.34408 0.269583 0.269584
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 25`: 5 `y`-boxes on `[0, 0.292]`. -/
lemma potMid_n25 (h R K y : ℝ) (hhl : 0.1472241569 ≤ h) (hhu : h ≤ 0.1472242064)
    (hrl : 0.0609822415 ≤ R - 1) (hru : R - 1 ≤ 0.0609822685) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1472241569 0.1472242064 0.0609822415 0.0609822685
      0.614973555 0.614974016 0.874991726
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1472241569 0.0609822415 0.0609822685 0.292 0.0423290854 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.08 with hb1 | hb1
  · exact potMid_box h R K y 0.1472241569 0.1472242064 0.0609822415 0.0609822685 0.614973555
        0.614974016 0.874991726 0 0.08
      1.126362 1.177716 1.257716 0.230663 (-1.647984) 0.563181 0.563181 0.405135 0.405136
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.18 with hb2 | hb2
  · exact potMid_box h R K y 0.1472241569 0.1472242064 0.0609822415 0.0609822685 0.614973555
        0.614974016 0.874991726 0.08 0.18
      0.961883 1.126364 1.306364 0.225793 (-1.623228) 0.468025 0.468026 0.353786 0.353787
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.235 with hb3 | hb3
  · exact potMid_box h R K y 0.1472241569 0.1472242064 0.0609822415 0.0609822685 0.614973555
        0.614974016 0.874991726 0.18 0.235
      0.857556 0.961885 1.196885 0.237536 (-1.405248) 0.401707 0.401708 0.308819 0.30882
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.27 with hb4 | hb4
  · exact potMid_box h R K y 0.1472241569 0.1472242064 0.0609822415 0.0609822685 0.614973555
        0.614974016 0.874991726 0.235 0.27
      0.793667 0.85756 1.12756 0.246628 (-1.24938) 0.363629 0.36363 0.283513 0.283514
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1472241569 0.1472242064 0.0609822415 0.0609822685 0.614973555
      0.614974016 0.874991726 0.27 0.292
      0.755493 0.793672 1.085672 0.252891 (-1.145521) 0.341063 0.341064 0.26819 0.268191
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 26`: 5 `y`-boxes on `[0, 0.288]`. -/
lemma potMid_n26 (h R K y : ℝ) (hhl : 0.1415616893 ≤ h) (hhu : h ≤ 0.1415617369)
    (hrl : 0.0586367707 ≤ R - 1) (hru : R - 1 ≤ 0.0586367967) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1415616893 0.1415617369 0.0586367707 0.0586367967
      0.618563563 0.618564028 0.879098048
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1415616893 0.0586367707 0.0586367967 0.288 0.0411853455 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.075 with hb1 | hb1
  · exact potMid_box h R K y 0.1415616893 0.1415617369 0.0586367707 0.0586367967 0.618563563
        0.618564028 0.879098048 0 0.075
      1.123789 1.170881 1.245881 0.223173 (-1.677089) 0.561894 0.561895 0.404068 0.404069
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.175 with hb2 | hb2
  · exact potMid_box h R K y 0.1415616893 0.1415617369 0.0586367707 0.0586367967 0.618563563
        0.618564028 0.879098048 0.075 0.175
      0.958172 1.123791 1.298791 0.217945 (-1.658505) 0.467079 0.46708 0.353802 0.353803
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.23 with hb3 | hb3
  · exact potMid_box h R K y 0.1415616893 0.1415617369 0.0586367707 0.0586367967 0.618563563
        0.618564028 0.879098048 0.175 0.23
      0.851878 0.958174 1.188174 0.229623 (-1.436233) 0.399923 0.399924 0.308269 0.30827
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.265 with hb4 | hb4
  · exact potMid_box h R K y 0.1415616893 0.1415617369 0.0586367707 0.0586367967 0.618563563
        0.618564028 0.879098048 0.23 0.265
      0.786773 0.851881 1.116881 0.238877 (-1.27511) 0.361339 0.36134 0.28259 0.282591
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1415616893 0.1415617369 0.0586367707 0.0586367967 0.618563563
      0.618564028 0.879098048 0.265 0.288
      0.746191 0.786778 1.074778 0.245132 (-1.168204) 0.337766 0.337767 0.266664 0.266665
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 27`: 5 `y`-boxes on `[0, 0.284]`. -/
lemma potMid_n27 (h R K y : ℝ) (hhl : 0.1363186638 ≤ h) (hhu : h ≤ 0.1363187096)
    (hrl : 0.0564650384 ≤ R - 1) (hru : R - 1 ≤ 0.0564650635) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1363186638 0.1363187096 0.0564650384 0.0564650635
      0.62192522 0.621925689 0.882943177
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1363186638 0.0564650384 0.0564650635 0.284 0.040056942 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.055 with hb1 | hb1
  · exact potMid_box h R K y 0.1363186638 0.1363187096 0.0564650384 0.0564650635 0.62192522
        0.621925689 0.882943177 0 0.055
      1.137733 1.164552 1.219552 0.217803 (-1.697456) 0.568866 0.568867 0.405602 0.405603
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.165 with hb2 | hb2
  · exact potMid_box h R K y 0.1363186638 0.1363187096 0.0564650384 0.0564650635 0.62192522
        0.621925689 0.882943177 0.055 0.165
      0.965182 1.137735 1.302735 0.209643 (-1.713528) 0.473876 0.473877 0.35985 0.359851
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.225 with hb3 | hb3
  · exact potMid_box h R K y 0.1363186638 0.1363187096 0.0564650384 0.0564650635 0.62192522
        0.621925689 0.882943177 0.165 0.225
      0.84721 0.965184 1.190184 0.221067 (-1.483175) 0.399476 0.399477 0.309079 0.30908
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.26 with hb4 | hb4
  · exact potMid_box h R K y 0.1363186638 0.1363187096 0.0564650384 0.0564650635 0.62192522
        0.621925689 0.882943177 0.225 0.26
      0.780883 0.847213 1.107213 0.231596 (-1.301064) 0.359482 0.359483 0.281905 0.281906
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1363186638 0.1363187096 0.0564650384 0.0564650635 0.62192522
      0.621925689 0.882943177 0.26 0.284
      0.737826 0.780887 1.064887 0.237838 (-1.191172) 0.334859 0.33486 0.26535 0.265351
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 28`: 5 `y`-boxes on `[0, 0.28]`. -/
lemma potMid_n28 (h R K y : ℝ) (hhl : 0.1314501401 ≤ h) (hhu : h ≤ 0.1314501843)
    (hrl : 0.0544484299 ≤ R - 1) (hru : R - 1 ≤ 0.0544484541) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1314501401 0.1314501843 0.0544484299 0.0544484541
      0.625079642 0.625080113 0.886551266
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1314501401 0.0544484299 0.0544484541 0.28 0.0389438933 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.065 with hb1 | hb1
  · exact potMid_box h R K y 0.1314501401 0.1314501843 0.0544484299 0.0544484541 0.625079642
        0.625080113 0.886551266 0 0.065
      1.120321 1.158675 1.223675 0.209742 (-1.732776) 0.56016 0.560161 0.402334 0.402335
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.17 with hb2 | hb2
  · exact potMid_box h R K y 0.1314501401 0.1314501843 0.0544484299 0.0544484541 0.625079642
        0.625080113 0.886551266 0.065 0.17
      0.943645 1.120322 1.290322 0.203356 (-1.729802) 0.461751 0.461752 0.352512 0.352513
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.225 with hb3 | hb3
  · exact potMid_box h R K y 0.1314501401 0.1314501843 0.0544484299 0.0544484541 0.625079642
        0.625080113 0.886551266 0.17 0.225
      0.833618 0.943647 1.168647 0.215792 (-1.484823) 0.392343 0.392344 0.304656 0.304657
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.26 with hb4 | hb4
  · exact potMid_box h R K y 0.1314501401 0.1314501843 0.0544484299 0.0544484541 0.625079642
        0.625080113 0.886551266 0.225 0.26
      0.766604 0.833621 1.093621 0.225415 (-1.31217) 0.353093 0.353094 0.278351 0.278352
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1314501401 0.1314501843 0.0544484299 0.0544484541 0.625079642
      0.625080113 0.886551266 0.26 0.28
      0.730325 0.766609 1.046609 0.232412 (-1.195856) 0.331483 0.331484 0.263275 0.263276
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 29`: 5 `y`-boxes on `[0, 0.276]`. -/
lemma potMid_n29 (h R K y : ℝ) (hhl : 0.1269173767 ≤ h) (hhu : h ≤ 0.1269174193)
    (hrl : 0.0525708978 ≤ R - 1) (hru : R - 1 ≤ 0.0525709212) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1269173767 0.1269174193 0.0525708978 0.0525709212
      0.628045419 0.628045893 0.88994358
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1269173767 0.0525708978 0.0525709212 0.276 0.0378462173 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.045 with hb1 | hb1
  · exact potMid_box h R K y 0.1269173767 0.1269174193 0.0525708978 0.0525709212 0.628045419
        0.628045893 0.88994358 0 0.045
      1.133813 1.153204 1.198204 0.205263 (-1.75111) 0.566906 0.566907 0.403869 0.40387
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.16 with hb2 | hb2
  · exact potMid_box h R K y 0.1269173767 0.1269174193 0.0525708978 0.0525709212 0.628045419
        0.628045893 0.88994358 0.045 0.16
      0.952594 1.133815 1.293815 0.196148 (-1.782247) 0.469381 0.469382 0.359032 0.359034
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.22 with hb3 | hb3
  · exact potMid_box h R K y 0.1269173767 0.1269174193 0.0525708978 0.0525709212 0.628045419
        0.628045893 0.88994358 0.16 0.22
      0.830586 0.952596 1.172596 0.208061 (-1.532757) 0.392597 0.392598 0.305832 0.305833
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.255 with hb4 | hb4
  · exact potMid_box h R K y 0.1269173767 0.1269174193 0.0525708978 0.0525709212 0.628045419
        0.628045893 0.88994358 0.22 0.255
      0.762346 0.830589 1.085589 0.218951 (-1.338195) 0.351939 0.35194 0.278046 0.278047
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1269173767 0.1269174193 0.0525708978 0.0525709212 0.628045419
      0.628045893 0.88994358 0.255 0.276
      0.723622 0.76235 1.03835 0.22592 (-1.21893) 0.329283 0.329284 0.262352 0.262353
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 30`: 5 `y`-boxes on `[0, 0.272]`. -/
lemma potMid_n30 (h R K y : ℝ) (hhl : 0.1226867974 ≤ h) (hhu : h ≤ 0.1226868387)
    (hrl : 0.0508185346 ≤ R - 1) (hru : R - 1 ≤ 0.0508185571) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1226867974 0.1226868387 0.0508185346 0.0508185571
      0.630838981 0.630839457 0.893138911
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1226867974 0.0508185346 0.0508185571 0.272 0.0367639319 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.035 with hb1 | hb1
  · exact potMid_box h R K y 0.1226867974 0.1226868387 0.0508185346 0.0508185571 0.630838981
        0.630839457 0.893138911 0 0.035
      1.135885 1.148097 1.183097 0.200132 (-1.773923) 0.567942 0.567943 0.403664 0.403665
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.155 with hb2 | hb2
  · exact potMid_box h R K y 0.1226867974 0.1226868387 0.0508185346 0.0508185571 0.630838981
        0.630839457 0.893138911 0.035 0.155
      0.952367 1.135887 1.290887 0.189948 (-1.819671) 0.470868 0.470869 0.361182 0.361183
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.215 with hb3 | hb3
  · exact potMid_box h R K y 0.1226867974 0.1226868387 0.0508185346 0.0508185571 0.630838981
        0.630839457 0.893138911 0.155 0.215
      0.828378 0.952369 1.167369 0.201841 (-1.564371) 0.392352 0.392353 0.306104 0.306105
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  rcases le_total y 0.25 with hb4 | hb4
  · exact potMid_box h R K y 0.1226867974 0.1226868387 0.0508185346 0.0508185571 0.630838981
        0.630839457 0.893138911 0.215 0.25
      0.7589 0.828381 1.078381 0.212825 (-1.364553) 0.351139 0.35114 0.277941 0.277942
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hb4 (by norm_num)
  exact potMid_box h R K y 0.1226867974 0.1226868387 0.0508185346 0.0508185571 0.630838981
      0.630839457 0.893138911 0.25 0.272
      0.717662 0.758904 1.030904 0.21976 (-1.242397) 0.327394 0.327395 0.261604 0.261605
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb4 hY (by norm_num)

/-- The case `n = 31`: 4 `y`-boxes on `[0, 0.269]`. -/
lemma potMid_n31 (h R K y : ℝ) (hhl : 0.1187291588 ≤ h) (hhu : h ≤ 0.1187291987)
    (hrl : 0.049179227 ≤ R - 1) (hru : R - 1 ≤ 0.0491792488) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1187291588 0.1187291987 0.049179227 0.0491792488
      0.633474906 0.633475385 0.896153934
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1187291588 0.049179227 0.0491792488 0.269 0.0359623285 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.14 with hb1 | hb1
  · exact potMid_box h R K y 0.1187291588 0.1187291987 0.049179227 0.0491792488 0.633474906
        0.633475385 0.896153934 0 0.14
      0.973304 1.14332 1.28332 0.184525 (-1.859165) 0.486652 0.486652 0.374332 0.374333
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.205 with hb2 | hb2
  · exact potMid_box h R K y 0.1187291588 0.1187291987 0.049179227 0.0491792488 0.633474906
        0.633475385 0.896153934 0.14 0.205
      0.837351 0.973306 1.178306 0.194299 (-1.62766) 0.39891 0.398911 0.311076 0.311077
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.245 with hb3 | hb3
  · exact potMid_box h R K y 0.1187291588 0.1187291987 0.049179227 0.0491792488 0.633474906
        0.633475385 0.896153934 0.205 0.245
      0.75622 0.837353 1.082353 0.205609 (-1.411118) 0.351493 0.351494 0.279035 0.279036
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.1187291588 0.1187291987 0.049179227 0.0491792488 0.633474906
      0.633475385 0.896153934 0.245 0.269
      0.710545 0.756224 1.025224 0.213747 (-1.267012) 0.324994 0.324995 0.260587 0.260588
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 32`: 4 `y`-boxes on `[0, 0.265]`. -/
lemma potMid_n32 (h R K y : ℝ) (hhl : 0.1150188726 ≤ h) (hhu : h ≤ 0.1150189113)
    (hrl : 0.0476423761 ≤ R - 1) (hru : R - 1 ≤ 0.0476423973) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1150188726 0.1150189113 0.0476423761 0.0476423973
      0.635966171 0.635966653 0.899003491
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1150188726 0.0476423761 0.0476423973 0.265 0.0349070187 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.13 with hb1 | hb1
  · exact potMid_box h R K y 0.1150188726 0.1150189113 0.0476423761 0.0476423973 0.635966171
        0.635966653 0.899003491 0 0.13
      0.984791 1.138841 1.268841 0.180018 (-1.882503) 0.492395 0.492396 0.376338 0.376339
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.2 with hb2 | hb2
  · exact potMid_box h R K y 0.1150188726 0.1150189113 0.0476423761 0.0476423973 0.635966171
        0.635966653 0.899003491 0.13 0.2
      0.836834 0.984793 1.184793 0.187685 (-1.677198) 0.400268 0.400269 0.312903 0.312904
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.24 with hb3 | hb3
  · exact potMid_box h R K y 0.1150188726 0.1150189113 0.0476423761 0.0476423973 0.635966171
        0.635966653 0.899003491 0.2 0.24
      0.754264 0.836836 1.076836 0.20006 (-1.438737) 0.35134 0.351342 0.279305 0.279306
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.1150188726 0.1150189113 0.0476423761 0.0476423973 0.635966171
      0.635966653 0.899003491 0.24 0.265
      0.705901 0.754268 1.019268 0.208161 (-1.291351) 0.323658 0.323659 0.260154 0.260155
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 33`: 4 `y`-boxes on `[0, 0.262]`. -/
lemma potMid_n33 (h R K y : ℝ) (hhl : 0.1115334522 ≤ h) (hhu : h ≤ 0.1115334897)
    (hrl : 0.0461986678 ≤ R - 1) (hru : R - 1 ≤ 0.0461986883) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1115334522 0.1115334897 0.0461986678 0.0461986883
      0.638324364 0.638324848 0.901700839
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1115334522 0.0461986678 0.0461986883 0.262 0.0341256667 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.12 with hb1 | hb1
  · exact potMid_box h R K y 0.1115334522 0.1115334897 0.0461986678 0.0461986883 0.638324364
        0.638324848 0.901700839 0 0.12
      0.996826 1.134634 1.254634 0.175803 (-1.905067) 0.498413 0.498413 0.378405 0.378406
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.195 with hb2 | hb2
  · exact potMid_box h R K y 0.1115334522 0.1115334897 0.0461986678 0.0461986883 0.638324364
        0.638324848 0.901700839 0.12 0.195
      0.837014 0.996828 1.191828 0.181418 (-1.726939) 0.401927 0.401928 0.314911 0.314912
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.235 with hb3 | hb3
  · exact potMid_box h R K y 0.1115334522 0.1115334897 0.0461986678 0.0461986883 0.638324364
        0.638324848 0.901700839 0.195 0.235
      0.752997 0.837016 1.072016 0.194764 (-1.466759) 0.351494 0.351495 0.279751 0.279752
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.1115334522 0.1115334897 0.0461986678 0.0461986883 0.638324364
      0.638324848 0.901700839 0.235 0.262
      0.699967 0.753 1.015 0.202673 (-1.316906) 0.321749 0.32175 0.259415 0.259416
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 34`: 4 `y`-boxes on `[0, 0.259]`. -/
lemma potMid_n34 (h R K y : ℝ) (hhl : 0.1082530565 ≤ h) (hhu : h ≤ 0.108253093)
    (hrl : 0.0448398834 ≤ R - 1) (hru : R - 1 ≤ 0.0448399033) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1082530565 0.108253093 0.0448398834 0.0448399033
      0.640559874 0.64056036 0.904257858
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1082530565 0.0448398834 0.0448399033 0.259 0.0333530058 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.125 with hb1 | hb1
  · exact potMid_box h R K y 0.1082530565 0.108253093 0.0448398834 0.0448399033 0.640559874
        0.64056036 0.904257858 0 0.125
      0.979135 1.130674 1.255674 0.170622 (-1.935098) 0.489567 0.489568 0.374557 0.374558
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.195 with hb2 | hb2
  · exact potMid_box h R K y 0.1082530565 0.108253093 0.0448398834 0.0448399033 0.640559874
        0.64056036 0.904257858 0.125 0.195
      0.826917 0.979137 1.174137 0.177864 (-1.728976) 0.396369 0.39637 0.311261 0.311262
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.235 with hb3 | hb3
  · exact potMid_box h R K y 0.1082530565 0.108253093 0.0448398834 0.0448399033 0.640559874
        0.64056036 0.904257858 0.195 0.235
      0.742125 0.826919 1.061919 0.190459 (-1.47737) 0.346558 0.346559 0.276953 0.276954
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.1082530565 0.108253093 0.0448398834 0.0448399033 0.640559874 0.64056036
      0.904257858 0.235 0.259
      0.694558 0.742129 1.001129 0.198943 (-1.321028) 0.319292 0.319293 0.257871 0.257872
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 35`: 4 `y`-boxes on `[0, 0.256]`. -/
lemma potMid_n35 (h R K y : ℝ) (hhl : 0.1051601121 ≤ h) (hhu : h ≤ 0.1051601474)
    (hrl : 0.0435587439 ≤ R - 1) (hru : R - 1 ≤ 0.0435587633) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1051601121 0.1051601474 0.0435587439 0.0435587633
      0.642682027 0.642682515 0.906685219
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1051601121 0.0435587439 0.0435587633 0.256 0.032589043 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.105 with hb1 | hb1
  · exact potMid_box h R K y 0.1051601121 0.1051601474 0.0435587439 0.0435587633 0.642682027
        0.642682515 0.906685219 0 0.105
      1.012249 1.12694 1.23194 0.167733 (-1.950851) 0.506124 0.506125 0.380756 0.380757
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.185 with hb2 | hb2
  · exact potMid_box h R K y 0.1051601121 0.1051601474 0.0435587439 0.0435587633 0.642682027
        0.642682515 0.906685219 0.105 0.185
      0.839333 1.012251 1.197251 0.170733 (-1.810172) 0.405316 0.405317 0.318309 0.31831
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.23 with hb3 | hb3
  · exact potMid_box h R K y 0.1051601121 0.1051601474 0.0435587439 0.0435587633 0.642682027
        0.642682515 0.906685219 0.185 0.23
      0.741959 0.839335 1.069335 0.184229 (-1.527597) 0.347976 0.347977 0.278676 0.278677
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.1051601121 0.1051601474 0.0435587439 0.0435587633 0.642682027
      0.642682515 0.906685219 0.23 0.256
      0.689644 0.741962 0.997962 0.193896 (-1.347094) 0.317817 0.317818 0.257379 0.25738
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 36`: 4 `y`-boxes on `[0, 0.253]`. -/
lemma potMid_n36 (h R K y : ℝ) (hhl : 0.1022389978 ≤ h) (hhu : h ≤ 0.1022390322)
    (hrl : 0.0423487788 ≤ R - 1) (hru : R - 1 ≤ 0.0423487976) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.1022389978 0.1022390322 0.0423487788 0.0423487976
      0.644699236 0.644699726 0.908992542
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.1022389978 0.0423487788 0.0423487976 0.253 0.0318337853 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.095 with hb1 | hb1
  · exact potMid_box h R K y 0.1022389978 0.1022390322 0.0423487788 0.0423487976 0.644699236
        0.644699726 0.908992542 0 0.095
      1.025145 1.123414 1.218414 0.164254 (-1.971351) 0.512572 0.512573 0.382869 0.38287
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.18 with hb2 | hb2
  · exact potMid_box h R K y 0.1022389978 0.1022390322 0.0423487788 0.0423487976 0.644699236
        0.644699726 0.908992542 0.095 0.18
      0.841413 1.025147 1.205147 0.16538 (-1.859656) 0.407825 0.407826 0.320823 0.320824
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.225 with hb3 | hb3
  · exact potMid_box h R K y 0.1022389978 0.1022390322 0.0423487788 0.0423487976 0.644699236
        0.644699726 0.908992542 0.18 0.225
      0.742394 0.841415 1.066415 0.179584 (-1.556977) 0.348881 0.348882 0.279562 0.279563
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.1022389978 0.1022390322 0.0423487788 0.0423487976 0.644699236
      0.644699726 0.908992542 0.225 0.253
      0.685196 0.742397 0.995397 0.189042 (-1.373704) 0.316536 0.316537 0.256999 0.257
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 37`: 4 `y`-boxes on `[0, 0.25]`. -/
lemma potMid_n37 (h R K y : ℝ) (hhl : 0.0994757817 ≤ h) (hhu : h ≤ 0.0994758152)
    (hrl : 0.0412042172 ≤ R - 1) (hru : R - 1 ≤ 0.0412042355) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.0994757817 0.0994758152 0.0412042172 0.0412042355
      0.646619096 0.646619588 0.911188515
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.0994757817 0.0412042172 0.0412042355 0.25 0.0310872395 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.1 with hb1 | hb1
  · exact potMid_box h R K y 0.0994757817 0.0994758152 0.0412042172 0.0412042355 0.646619096
        0.646619588 0.911188515 0 0.1
      1.009714 1.120079 1.220079 0.159745 (-2.000152) 0.504857 0.504857 0.379699 0.3797
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.18 with hb2 | hb2
  · exact potMid_box h R K y 0.0994757817 0.0994758152 0.0412042172 0.0412042355 0.646619096
        0.646619588 0.911188515 0.1 0.18
      0.832612 1.009716 1.189716 0.162299 (-1.863729) 0.402856 0.402857 0.317462 0.317463
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.225 with hb3 | hb3
  · exact potMid_box h R K y 0.0994757817 0.0994758152 0.0412042172 0.0412042355 0.646619096
        0.646619588 0.911188515 0.18 0.225
      0.732709 0.832614 1.057614 0.175895 (-1.567751) 0.34445 0.344451 0.277028 0.277029
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.0994757817 0.0994758152 0.0412042172 0.0412042355 0.646619096
      0.646619588 0.911188515 0.225 0.25
      0.681189 0.732712 0.982712 0.185923 (-1.377305) 0.314698 0.314699 0.255813 0.255814
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 38`: 4 `y`-boxes on `[0, 0.248]`. -/
lemma potMid_n38 (h R K y : ℝ) (hhl : 0.096857998 ≤ h) (hhu : h ≤ 0.0968580305)
    (hrl : 0.0401198957 ≤ R - 1) (hru : R - 1 ≤ 0.0401199135) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.096857998 0.0968580305 0.0401198957 0.0401199135
      0.648448488 0.648448981 0.91328101
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.096857998 0.0401198957 0.0401199135 0.248 0.0305943857 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.09 with hb1 | hb1
  · exact potMid_box h R K y 0.096857998 0.0968580305 0.0401198957 0.0401199135 0.648448488
        0.648448981 0.91328101 0 0.09
      1.023444 1.116919 1.206919 0.15666 (-2.01961) 0.511722 0.511722 0.381994 0.381995
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.175 with hb2 | hb2
  · exact potMid_box h R K y 0.096857998 0.0968580305 0.0401198957 0.0401199135 0.648448488
        0.648448981 0.91328101 0.09 0.175
      0.835659 1.023446 1.198446 0.15736 (-1.913787) 0.405802 0.405803 0.320219 0.32022
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.22 with hb3 | hb3
  · exact potMid_box h R K y 0.096857998 0.0968580305 0.0401198957 0.0401199135 0.648448488
        0.648448981 0.91328101 0.175 0.22
      0.734091 0.835661 1.055661 0.171605 (-1.597668) 0.345776 0.345777 0.278162 0.278163
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.096857998 0.0968580305 0.0401198957 0.0401199135 0.648448488
      0.648448981 0.91328101 0.22 0.248
      0.675588 0.734094 0.982094 0.181263 (-1.405364) 0.312895 0.312896 0.255143 0.255144
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 39`: 4 `y`-boxes on `[0, 0.245]`. -/
lemma potMid_n39 (h R K y : ℝ) (hhl : 0.0943744595 ≤ h) (hhu : h ≤ 0.0943744913)
    (hrl : 0.0390911804 ≤ R - 1) (hru : R - 1 ≤ 0.0390911978) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.0943744595 0.0943744913 0.0390911804 0.0390911978
      0.650193659 0.650194155 0.915277171
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.0943744595 0.0390911804 0.0390911978 0.245 0.0298623749 hhl hrl
      hru hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.07 with hb1 | hb1
  · exact potMid_box h R K y 0.0943744595 0.0943744913 0.0390911804 0.0390911978 0.650193659
        0.650194155 0.915277171 0 0.07
      1.053812 1.113921 1.183921 0.154588 (-2.03207) 0.526906 0.526906 0.387138 0.387139
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.165 with hb2 | hb2
  · exact potMid_box h R K y 0.0943744595 0.0943744913 0.0390911804 0.0390911978 0.650193659
        0.650194155 0.915277171 0.07 0.165
      0.85103 1.053814 1.218814 0.151765 (-1.988842) 0.41613 0.416131 0.328142 0.328143
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.215 with hb3 | hb3
  · exact potMid_box h R K y 0.0943744595 0.0943744913 0.0390911804 0.0390911978 0.650193659
        0.650194155 0.915277171 0.165 0.215
      0.736012 0.851032 1.066032 0.166117 (-1.651597) 0.3481 0.348101 0.280438 0.280439
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.0943744595 0.0943744913 0.0390911804 0.0390911978 0.650193659
      0.650194155 0.915277171 0.215 0.245
      0.672373 0.736015 0.981015 0.176901 (-1.433204) 0.312136 0.312137 0.25507 0.255071
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- The case `n = 40`: 4 `y`-boxes on `[0, 0.242]`. -/
lemma potMid_n40 (h R K y : ℝ) (hhl : 0.0920150981 ≤ h) (hhu : h ≤ 0.092015129)
    (hrl : 0.0381139009 ≤ R - 1) (hru : R - 1 ≤ 0.0381139179) (hK : K = (R ^ 2 - 1) / 2)
    (hy0 : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0) :
    1 ≤ (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) +
      Real.log ((h + K / (R - Real.cos (y + (h + K / (R - Real.cos y))))) /
        (h + K / (R - Real.cos y))) / 2 := by
  obtain ⟨hμl, hμu, hlu⟩ := potMid_mu_lam h R K 0.0920150981 0.092015129 0.0381139009 0.0381139179
      0.651860294 0.651860792 0.917183501
    hhl hhu hrl hru hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potMid_arc h R K y 0.0920150981 0.0381139009 0.0381139179 0.242 0.029139094 hhl hrl hru
      hK (by norm_num)
    (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.08 with hb1 | hb1
  · exact potMid_box h R K y 0.0920150981 0.092015129 0.0381139009 0.0381139179 0.651860294
        0.651860792 0.917183501 0 0.08
      1.032178 1.111073 1.191073 0.150198 (-2.063059) 0.516089 0.516089 0.38307 0.383071
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hy0 hb1 (by norm_num)
  rcases le_total y 0.17 with hb2 | hb2
  · exact potMid_box h R K y 0.0920150981 0.092015129 0.0381139009 0.0381139179 0.651860294
        0.651860792 0.917183501 0.08 0.17
      0.831418 1.03218 1.20218 0.14931 (-1.983705) 0.405233 0.405234 0.321132 0.321133
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb1 hb2 (by norm_num)
  rcases le_total y 0.215 with hb3 | hb3
  · exact potMid_box h R K y 0.0920150981 0.092015129 0.0381139009 0.0381139179 0.651860294
        0.651860792 0.917183501 0.17 0.215
      0.727308 0.83142 1.04642 0.164279 (-1.638592) 0.343349 0.34335 0.277144 0.277145
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb2 hb3 (by norm_num)
  exact potMid_box h R K y 0.0920150981 0.092015129 0.0381139009 0.0381139179 0.651860294
      0.651860792 0.917183501 0.215 0.242
      0.669536 0.72731 0.96931 0.174257 (-1.436472) 0.310819 0.31082 0.254191 0.254192
      hhl hhu hrl hru hK (by norm_num) (by norm_num) hμl hμu hlu hb3 hY (by norm_num)

/-- **The elementary inequality** for `11 ≤ n ≤ 40`. -/
theorem pot_step_before_elementary_mid (n : ℕ) (hn : 11 ≤ n) (hn' : n ≤ 40) (h R K y : ℝ)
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
  obtain ⟨b1, b2, b3, b4⟩ := potMid_hr_bounds n (by omega) h R hh hR
  interval_cases n
  · exact potMid_n11 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n12 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n13 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n14 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n15 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n16 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n17 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n18 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n19 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n20 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n21 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n22 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n23 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n24 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n25 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n26 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n27 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n28 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n29 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n30 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n31 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n32 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n33 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n34 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n35 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n36 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n37 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n38 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n39 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq
  · exact potMid_n40 h R K y (le_trans (by norm_num) b1) (le_trans b2 (by norm_num))
      (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK hy0 hyπ hq

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
