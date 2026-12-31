module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Survey.Evacuation.Shared.PotlbCoefMulSlope
public import MobilityMatters.Survey.Evacuation.Shared.PotlgHrBounds
public import MobilityMatters.Survey.Evacuation.Shared.PotlgWBounds
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundTools
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.Evacuation.Shared.PotlgArctanPiece
public import MobilityMatters.Survey.Evacuation.Shared.DupPotlgArctanSubLe
public import MobilityMatters.Survey.Evacuation.Shared.DupPotlgArctanTotal

@[expose] public section

/-!
# The elementary inequality behind the potential step, `41 ≤ n ≤ 599`

Subtask of hub task 555 (`pot_step_before_elementary`, `DiskPriorityPotentialLeftBound.lean`):
the same inequality, for `41 ≤ n ≤ 599`. With `A(t) = h + K/(R - cos t)`, `z = y + A(y)`,
`E = h(R-1) + K`, `F = (3/10) h`, `κ = √(F/E)`: `1 ≤ A(y)/h - K/(h√(EF)) (arctan(κz) - arctan(κy))
+ log(A(z)/A(y))/2` for `h = 2(2-√2)π/n`, `R = 1 + 4(√2-1)π/n - h`, `K = (R²-1)/2`, `y ∈ [0, π]`,
`q(cos y) ≤ 0`. Numerical margin (left side minus 1, minimum over `y`, always at `y = ψ*`):
0.18 at n = 40, 0.61 at n = 100, 3.0 at n = 400, and growing about like 0.008 n.

Proof (monotone box enclosure in `y` and in `n`, exact rational certificates). Write
`r = R - 1`, `G(w) = w/h - K/(h√(EF)) arctan(κw)` (`potLgG`); the left side is
`G(z) - G(y) + log(A(z)/A(y))/2` (`potLg_lhs_eq`). `G' = (r + 0.3w²)/(E + 0.3hw²)` decreases in
`ε = π/n` at fixed `w` (`potLg_G_deriv`, `potLg_G_mono`, by the mean value theorem), so on a
range `n₁ ≤ n ≤ n₂` the `G` increment is at least its value at the reference parameters
`h₁ = h(n₁)`, `R₁ = R(n₁)`, which are known to 10 decimals. `A(t)` is increasing in `h` and
`r` (`potLg_frac_mono`), so its bounds use `h(n₂), r(n₂)` and `h(n₁), r(n₁)`
(`potLg_A_bounds`). The rest follows the `11 ≤ n ≤ 40` subtask (helpers named
`potLg_*`; four of them apply `Shared.DupPotlgArctanSubLe`): end of the arc (`potLg_arc`), `log` by `log_ge_artanh`, the `arctan` difference
split at `y + aL/2`, `y + aL` with the Taylor bound `arctan_le_taylor9` (`potLg_G1_bound`), one
box (`potLg_box`). 17 ranges (`41-43`, …, `507-599`), 112 `y`-boxes; certificates generated in
exact rational arithmetic (slack at least `0.001` per box).

| source | Lean name | status |
| --- | --- | --- |
| the inequality for `41 ≤ n ≤ 599` | `pot_step_before_elementary_large` | PROVED (with the Tools lemmas) |
| `G` increment monotone in `ε` | `potLg_G_mono` | PROVED |
| one box | `potLg_box` | PROVED |
| the range `n₁ ≤ n ≤ n₂` | `potLg_r41_43` … `potLg_r507_599` | PROVED |

The Tools lemmas used are `arctan_le_taylor9`, `arctan_sub_eq_of_nonneg`, `cos_le_taylor4`,
`cos_ge_taylor6` and `log_ge_artanh` (subtask of 555 in `DiskPriorityPotentialLeftBoundTools`).
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper

/-- `arctan` is `1`-Lipschitz on `[0, ∞)` (from the subtraction formula). -/
lemma potLg_arctan_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.arctan v - Real.arctan u ≤ v - u :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_arctan_sub_le hu huv

/-- One `arctan` piece over `[u, u + d]`, `u ≥ u₁ ≥ 0`, bounded by the Taylor polynomial at
`w = d / (1 + κ² u₁ (u₁ + d))`. -/
lemma potLg_arctan_piece (κ u u1 d : ℝ) (hκ : 0 ≤ κ) (hu1 : 0 ≤ u1) (hu : u1 ≤ u)
    (hd : 0 ≤ d) :
    Real.arctan ((u + d) * κ) - Real.arctan (u * κ) ≤
      κ * (d / (1 + κ ^ 2 * u1 * (u1 + d)) -
        κ ^ 2 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 3 / 3 +
        (κ ^ 2) ^ 2 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 5 / 5 -
        (κ ^ 2) ^ 3 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 7 / 7 +
        (κ ^ 2) ^ 4 * (d / (1 + κ ^ 2 * u1 * (u1 + d))) ^ 9 / 9) :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_arctan_piece κ u u1 d hκ hu1 hu hd

/-- The Taylor polynomial `T(w, μ)` is bounded on a box (termwise). -/
lemma potLg_T_le {w μ wL wU μl μu : ℝ} (hw : wL ≤ w) (hw' : w ≤ wU) (hwL : 0 ≤ wL)
    (hμ : μl ≤ μ) (hμ' : μ ≤ μu) (hμl : 0 ≤ μl) :
    w - μ * w ^ 3 / 3 + μ ^ 2 * w ^ 5 / 5 - μ ^ 3 * w ^ 7 / 7 + μ ^ 4 * w ^ 9 / 9 ≤
      wU - μl * wL ^ 3 / 3 + μu ^ 2 * wU ^ 5 / 5 - μl ^ 3 * wL ^ 7 / 7 +
        μu ^ 4 * wU ^ 9 / 9 :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_T_le hw hw' hwL hμ hμ' hμl

/-- Bounds on `h` and `r = R - 1` from `π` and `√2`. -/
lemma potLg_hr_bounds (n : ℕ) (hn : 1 ≤ n) (h R : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h) :
    2 * (2 - 1.41421357) * 3.141592 / (n : ℝ) ≤ h ∧
      h ≤ 2 * (2 - 1.41421356) * 3.141593 / (n : ℝ) ∧
      (6 * 1.41421356 - 8) * 3.141592 / (n : ℝ) ≤ R - 1 ∧
      R - 1 ≤ (6 * 1.41421357 - 8) * 3.141593 / (n : ℝ) :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_hr_bounds n hn h R hh hR

/-- Bounds on `μ = F/E` and `λ = K/E`. -/
lemma potLg_mu_lam (h R K hl hu rl ru μl μu lu : ℝ) (hhl : hl ≤ h) (hhu : h ≤ hu)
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
lemma potLg_coef_mul_slope (h K E F : ℝ) (hE : 0 < E) (hF : 0 < F) :
    K / (h * Real.sqrt (E * F)) * Real.sqrt (F / E) = K / (h * E) :=
  MobilityMatters.Survey.Evacuation.Shared.potlb_coef_mul_slope h K E F hE hF

/-- The arc `q(cos y) ≤ 0` ends before `Y0`: with `s0 ≤ 1 - (1 - Y0²/2 + Y0⁴/24)`,
`2q` at `1 - s0` is positive (interval bounds in `h`, `r`) and increasing in `s = 1 - cos y`. -/
lemma potLg_arc (h R K y hl rl ru Y0 s0 : ℝ) (hhl : hl ≤ h) (hrl : rl ≤ R - 1)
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

/-- Enclosure of `w = d / (1 + μ u v)`. -/
lemma potLg_w_bounds (μ μl μu d u v wL wU : ℝ) (hμ1 : μl ≤ μ) (hμ2 : μ ≤ μu)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hμl : 0 ≤ μl) (hwL : 0 ≤ wL) (hwU : 0 ≤ wU)
    (n1 : wL * (1 + μu * u * v) ≤ d)
    (n2 : d ≤ wU * (1 + μl * u * v)) :
    wL ≤ d / (1 + μ * u * v) ∧ d / (1 + μ * u * v) ≤ wU :=
  MobilityMatters.Survey.Evacuation.Shared.potlg_w_bounds μ μl μu d u v wL wU hμ1 hμ2 hu hv hμl hwL
    hwU n1 n2

/-- The `arctan` difference over `[y, y + a]`, `a ≥ aL`, split at `y + aL/2` and `y + aL`. -/
lemma potLg_arctan_total (κ y y1 a aL μl μu w1L w1U w2L w2U : ℝ) (hκ : 0 ≤ κ)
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

/-- `r ↦ r(r+2)/(2(r+s))` is increasing on `(0, ∞)` for `s ≥ 0`. -/
lemma potLg_frac_mono {r r' s : ℝ} (hr : 0 < r) (hrr : r ≤ r') (hs : 0 ≤ s) :
    r * (r + 2) / 2 / (r + s) ≤ r' * (r' + 2) / 2 / (r' + s) := by
  have hr' : 0 < r' := hr.trans_le hrr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : r' * (r' + 2) / 2 * (r + s) - r * (r + 2) / 2 * (r' + s) =
      (r' - r) * (r * r' + s * (r + r') + 2 * s) / 2 := by ring
  have : 0 ≤ (r' - r) * (r * r' + s * (r + r') + 2 * s) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- Bounds on the step `a = A(y)` and on `A(y + a)` over a `y`-box, for `h ∈ [hl, hu]` and
`r = R - 1 ∈ [rl, ru]`: `A` is increasing in `h` and in `r` (`potLg_frac_mono`). -/
lemma potLg_A_bounds (h R K y hl hu rl ru y1 y2 aL aU zU bL : ℝ)
    (hhl : hl ≤ h) (hhu : h ≤ hu) (hrl : rl ≤ R - 1) (hru : R - 1 ≤ ru)
    (hK : K = (R ^ 2 - 1) / 2) (hl0 : 0 < hl) (hrl0 : 0 < rl) (hy1 : y1 ≤ y) (hy2 : y ≤ y2)
    (n0 : 0 ≤ y1)
    (n1 : aL ≤ hl + rl * (rl + 2) / 2 / (1 + rl - (1 - y2 ^ 2 / 2 + y2 ^ 4 / 24 - y2 ^ 6 / 720)))
    (n2 : 0 < 1 + ru - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24))
    (n3 : hu + ru * (ru + 2) / 2 / (1 + ru - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24)) ≤ aU)
    (n4 : y2 + aU ≤ zU) (n5 : zU ≤ 3.14)
    (n7 : bL ≤
      hl + rl * (rl + 2) / 2 / (1 + rl - (1 - zU ^ 2 / 2 + zU ^ 4 / 24 - zU ^ 6 / 720))) :
    aL ≤ h + K / (R - Real.cos y) ∧ h + K / (R - Real.cos y) ≤ aU ∧
      bL ≤ h + K / (R - Real.cos (y + (h + K / (R - Real.cos y)))) ∧ 0 < K ∧
      0 < h + K / (R - Real.cos y) := by
  set r := R - 1 with hr
  have hr0 : 0 < r := by linarith
  have hKr : K = r * (r + 2) / 2 := by rw [hK, hr]; ring
  have hK0 : 0 < K := by rw [hKr]; positivity
  have hpi := Real.pi_gt_d2
  have hy0 : 0 ≤ y := n0.trans hy1
  have hru0 : 0 < ru := by linarith
  have hKuDl : 0 ≤ ru * (ru + 2) / 2 / (1 + ru - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24)) := by
    apply div_nonneg _ n2.le; positivity
  have hy2π : y2 ≤ Real.pi := by linarith
  have hyπ : y ≤ Real.pi := hy2.trans hy2π
  have hc2 : Real.cos y2 ≤ Real.cos y := Real.cos_le_cos_of_nonneg_of_le_pi hy0 hy2π hy2
  have hc1 : Real.cos y ≤ Real.cos y1 := Real.cos_le_cos_of_nonneg_of_le_pi n0 hyπ hy1
  have t6 := cos_ge_taylor6 y2
  have t4 := cos_le_taylor4 y1
  have hcle := Real.cos_le_one y
  have hDe : R - Real.cos y = r + (1 - Real.cos y) := by rw [hr]; ring
  have hs0 : 0 ≤ 1 - Real.cos y := by linarith
  have ha_lo : aL ≤ h + K / (R - Real.cos y) := by
    have e1 : rl * (rl + 2) / 2 / (1 + rl - (1 - y2 ^ 2 / 2 + y2 ^ 4 / 24 - y2 ^ 6 / 720)) ≤
        rl * (rl + 2) / 2 / (rl + (1 - Real.cos y)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
    have e2 := potLg_frac_mono hrl0 hrl hs0
    rw [hDe, hKr]; linarith
  have ha_hi : h + K / (R - Real.cos y) ≤ aU := by
    have e1 : ru * (ru + 2) / 2 / (ru + (1 - Real.cos y)) ≤
        ru * (ru + 2) / 2 / (1 + ru - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24)) := by
      apply div_le_div_of_nonneg_left (by nlinarith) n2; linarith
    have e2 := potLg_frac_mono hr0 hru hs0
    rw [hDe, hKr]; linarith
  have ha0 : 0 < h + K / (R - Real.cos y) := by
    have : 0 < K / (R - Real.cos y) := div_pos hK0 (by linarith)
    linarith
  refine ⟨ha_lo, ha_hi, ?_, hK0, ha0⟩
  set z := y + (h + K / (R - Real.cos y)) with hz
  have hz0 : 0 ≤ z := by linarith
  have hzU : z ≤ zU := by linarith
  have hcz : Real.cos zU ≤ Real.cos z :=
    Real.cos_le_cos_of_nonneg_of_le_pi hz0 (by linarith) hzU
  have t6z := cos_ge_taylor6 zU
  have hczle := Real.cos_le_one z
  have hDz : R - Real.cos z = r + (1 - Real.cos z) := by rw [hr]; ring
  have hsz : 0 ≤ 1 - Real.cos z := by linarith
  have e1 : rl * (rl + 2) / 2 / (1 + rl - (1 - zU ^ 2 / 2 + zU ^ 4 / 24 - zU ^ 6 / 720)) ≤
      rl * (rl + 2) / 2 / (rl + (1 - Real.cos z)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
  have e2 := potLg_frac_mono hrl0 hrl hsz
  rw [hDz, hKr]; linarith

/-- `G(w) = w/h - C0 arctan(κ w)` with `K = r(r+2)/2`, `E = hr + K`, `F = 3h/10`,
`κ = √(F/E)`, `C0 = K/(h√(EF))`; the left side of the inequality is
`G(y + A(y)) - G(y) + log(A(z)/A(y))/2`. -/
noncomputable def potLgG (h r w : ℝ) : ℝ :=
  w / h - (r * (r + 2) / 2) / (h * Real.sqrt ((h * r + r * (r + 2) / 2) * (h * (3 / 10)))) *
    Real.arctan (w * Real.sqrt (h * (3 / 10) / (h * r + r * (r + 2) / 2)))

/-- `G' (w) = (r + 0.3 w²)/(E + 0.3 h w²)`. -/
lemma potLg_G_deriv (h r w : ℝ) (hh : 0 < h) (hr : 0 < r) :
    HasDerivAt (potLgG h r) ((r + 3 / 10 * w ^ 2) /
      (h * r + r * (r + 2) / 2 + 3 / 10 * h * w ^ 2)) w := by
  set E := h * r + r * (r + 2) / 2 with hE
  set F := h * (3 / 10) with hF
  have hE0 : 0 < E := by rw [hE]; positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  set κ := Real.sqrt (F / E) with hκ
  set C0 := (r * (r + 2) / 2) / (h * Real.sqrt (E * F)) with hC0
  have hκsq : κ ^ 2 = F / E := Real.sq_sqrt (by positivity)
  have hC0κ : C0 * κ = (r * (r + 2) / 2) / (h * E) := potLg_coef_mul_slope h _ E F hE0 hF0
  have d1 : HasDerivAt (fun w => w * κ) κ w := by
    simpa using (hasDerivAt_id w).mul_const κ
  have d2 := (d1.arctan).const_mul C0
  have d3 := ((hasDerivAt_id w).div_const h).sub d2
  have e : (fun w => potLgG h r w) = fun w => id w / h - C0 * Real.arctan (w * κ) := by
    funext w; simp [potLgG, hE, hF, hκ, hC0]
  rw [show potLgG h r = fun w => potLgG h r w from rfl, e]
  convert d3 using 1
  have hden : 0 < E + 3 / 10 * h * w ^ 2 := by positivity
  have e2 : C0 * (1 / (1 + (w * κ) ^ 2) * κ) = (C0 * κ) / (1 + w ^ 2 * κ ^ 2) := by
    rw [mul_pow]; field_simp
  rw [e2, hC0κ, hκsq]
  field_simp
  rw [hE, hF]
  ring

/-- **Monotonicity in `ε`**: the increment of `G` over `[u, v]` does not decrease when `h` and
`r` are scaled by `t ∈ (0, 1]` (the integrand `G'` decreases in `ε = π/n`). -/
lemma potLg_G_mono (h1 r1 t u v : ℝ) (hh1 : 0 < h1) (hr1 : 0 < r1) (ht0 : 0 < t)
    (ht1 : t ≤ 1) (huv : u ≤ v) :
    potLgG h1 r1 v - potLgG h1 r1 u ≤ potLgG (t * h1) (t * r1) v - potLgG (t * h1) (t * r1) u := by
  have hh : 0 < t * h1 := mul_pos ht0 hh1
  have hr : 0 < t * r1 := mul_pos ht0 hr1
  set D := fun w => potLgG (t * h1) (t * r1) w - potLgG h1 r1 w with hD
  have hderiv : ∀ w, HasDerivAt D ((t * r1 + 3 / 10 * w ^ 2) /
      (t * h1 * (t * r1) + t * r1 * (t * r1 + 2) / 2 + 3 / 10 * (t * h1) * w ^ 2) -
      (r1 + 3 / 10 * w ^ 2) / (h1 * r1 + r1 * (r1 + 2) / 2 + 3 / 10 * h1 * w ^ 2)) w :=
    fun w => (potLg_G_deriv _ _ w hh hr).sub (potLg_G_deriv _ _ w hh1 hr1)
  have hmono : Monotone D := by
    apply monotone_of_deriv_nonneg (fun w => (hderiv w).differentiableAt)
    intro w
    rw [(hderiv w).deriv, sub_nonneg]
    have hw := sq_nonneg w
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (t * h1 * (t * r1) + t * r1 * (t * r1 + 2) / 2 + 3 / 10 * (t * h1) * w ^ 2) =
      t * (r1 * (1 + t * (h1 + r1 / 2)) + 3 / 10 * h1 * w ^ 2) := by ring
    rw [e1]
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith [mul_nonneg (mul_nonneg h1t hw)
        (mul_nonneg hr1.le (by positivity : (0:ℝ) ≤ 1 + t * (h1 + r1 / 2))),
      mul_nonneg (mul_nonneg h1t ht0.le)
        (mul_nonneg hr1.le (mul_nonneg hr1.le (by positivity : (0:ℝ) ≤ h1 + r1 / 2))),
      mul_nonneg (mul_nonneg h1t ht0.le)
        (mul_nonneg hw (mul_nonneg hr1.le (by positivity : (0:ℝ) ≤ h1 + r1 / 2))),
      mul_nonneg (mul_nonneg h1t hw) (mul_nonneg hw hh1.le)]
  have := hmono huv
  simp only [hD] at this
  linarith

/-- The left side of the inequality in terms of `G`. -/
lemma potLg_lhs_eq (h R K y : ℝ) (hK : K = (R ^ 2 - 1) / 2) :
    (h + K / (R - Real.cos y)) / h -
        K / (h * Real.sqrt ((h * (R - 1) + K) * (h * (3 / 10)))) *
          (Real.arctan ((y + (h + K / (R - Real.cos y))) *
              Real.sqrt (h * (3 / 10) / (h * (R - 1) + K))) -
            Real.arctan (y * Real.sqrt (h * (3 / 10) / (h * (R - 1) + K)))) =
      potLgG h (R - 1) (y + (h + K / (R - Real.cos y))) - potLgG h (R - 1) y := by
  have hK' : (R - 1) * ((R - 1) + 2) / 2 = K := by rw [hK]; ring
  simp only [potLgG, hK']
  ring

/-- The `G` increment at the reference parameters `(h₁, R₁)` over `[y, y + a]`, `a ≥ aL`,
`y ≥ y₁`: Taylor enclosure of the `arctan` difference. -/
lemma potLg_G1_bound (h1 R1 K1 y a h1u μl μu lu y1 aL c w1L w1U w2L w2U : ℝ)
    (hh1 : 0 < h1) (hh1u : h1 ≤ h1u) (hR1 : 1 < R1) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (hμl : μl ≤ h1 * (3 / 10) / (h1 * (R1 - 1) + K1))
    (hμu : h1 * (3 / 10) / (h1 * (R1 - 1) + K1) ≤ μu)
    (hlu : K1 / (h1 * (R1 - 1) + K1) ≤ lu) (hy1 : y1 ≤ y) (ha : aL ≤ a)
    (n0 : 0 ≤ y1) (nμ : 0 ≤ μl) (naL : 0 ≤ aL)
    (n11 : 0 ≤ w1L) (n12 : 0 ≤ w1U) (n11' : w1L * (1 + μu * y1 * (y1 + aL / 2)) ≤ aL / 2)
    (n12' : aL / 2 ≤ w1U * (1 + μl * y1 * (y1 + aL / 2)))
    (n14 : 0 ≤ w2L) (n15 : 0 ≤ w2U)
    (n14' : w2L * (1 + μu * (y1 + aL / 2) * (y1 + aL / 2 + aL / 2)) ≤ aL / 2)
    (n15' : aL / 2 ≤ w2U * (1 + μl * (y1 + aL / 2) * (y1 + aL / 2 + aL / 2)))
    (n16 : 0 ≤ (w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^ 7 / 7 + μu ^ 4 *
          w1U ^ 9 / 9) + (w2U - μl * w2L ^ 3 / 3 + μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 * w2L ^ 7 / 7 +
          μu ^ 4 * w2U ^ 9 / 9))
    (nc : 0 ≤ c)
    (n18 : h1u * c ≤ aL - lu * ((w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^
          7 / 7 + μu ^ 4 * w1U ^ 9 / 9) + (w2U - μl * w2L ^ 3 / 3 + μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 *
          w2L ^ 7 / 7 + μu ^ 4 * w2U ^ 9 / 9))) :
    c ≤ potLgG h1 (R1 - 1) (y + a) - potLgG h1 (R1 - 1) y := by
  have hK1' : (R1 - 1) * ((R1 - 1) + 2) / 2 = K1 := by rw [hK1]; ring
  have hr0 : 0 < R1 - 1 := by linarith
  have hK0 : 0 < K1 := by rw [← hK1']; positivity
  simp only [potLgG, hK1']
  set E := h1 * (R1 - 1) + K1 with hE
  set F := h1 * (3 / 10) with hF
  have hE0 : 0 < E := by rw [hE]; positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  set κ := Real.sqrt (F / E) with hκ
  set C0 := K1 / (h1 * Real.sqrt (E * F)) with hC0
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  have hC0κ : C0 * κ = K1 / (h1 * E) := potLg_coef_mul_slope h1 K1 E F hE0 hF0
  have hκsq : κ ^ 2 = F / E := Real.sq_sqrt (by positivity)
  have hμ1 : μl ≤ κ ^ 2 := by rw [hκsq]; exact hμl
  have hμ2 : κ ^ 2 ≤ μu := by rw [hκsq]; exact hμu
  have hdiff := potLg_arctan_total κ y y1 a aL μl μu w1L w1U w2L w2U hκ0 hμ1 hμ2 n0 hy1 naL
    ha nμ n11 n12 n11' n12' n14 n15 n14' n15'
  set Tu := (w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^ 7 / 7 + μu ^ 4 * w1U ^ 9
      / 9) + (w2U - μl * w2L ^ 3 / 3 + μu ^ 2 * w2U ^ 5 / 5 - μl ^ 3 * w2L ^ 7 / 7 + μu ^ 4 * w2U ^
      9 / 9) with hTu
  set lam := K1 / E with hlam
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one hE0, hE]; linarith [mul_pos hh1 hr0]
  have hCl : C0 * κ = lam / h1 := by rw [hC0κ, hlam]; field_simp
  have ht : C0 * (Real.arctan ((y + a) * κ) - Real.arctan (y * κ)) ≤
      lam / h1 * ((a - aL) + Tu) := by
    have := mul_le_mul_of_nonneg_left hdiff hC00
    calc _ ≤ _ := this
      _ = C0 * κ * ((a - aL) + Tu) := by ring
      _ = _ := by rw [hCl]
  have hmain : c ≤ a / h1 - lam / h1 * ((a - aL) + Tu) := by
    have e : a / h1 - lam / h1 * ((a - aL) + Tu) = (a - lam * ((a - aL) + Tu)) / h1 := by
      field_simp
    rw [e, le_div_iff₀ hh1]
    have q1 : h1 * c ≤ h1u * c := mul_le_mul_of_nonneg_right hh1u nc
    have q2 : lam * Tu ≤ lu * Tu := mul_le_mul_of_nonneg_right hlu n16
    have q3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam) (by linarith : (0 : ℝ) ≤ a - aL)
    linarith
  have e3 : (y + a) / h1 - C0 * Real.arctan ((y + a) * κ) - (y / h1 - C0 * Real.arctan (y * κ)) =
      a / h1 - C0 * (Real.arctan ((y + a) * κ) - Real.arctan (y * κ)) := by ring
  rw [e3]
  linarith

/-- **One box**: `h ∈ [hl, hu]`, `R - 1 ∈ [rl, ru]` (an `n`-range), `y ∈ [y1, y2]`; the reference
parameters `(h₁, R₁)` (the smallest `n` of the range) satisfy `h = t h₁`, `R - 1 = t (R₁ - 1)`,
`t ∈ (0, 1]`. All side conditions are rational. -/
lemma potLg_box (h R K y t h1 R1 K1 hl hu rl ru h1u μl μu lu y1 y2 aL aU zU bL l
    w1L w1U w2L w2U : ℝ)
    (hhl : hl ≤ h) (hhu : h ≤ hu) (hrl : rl ≤ R - 1) (hru : R - 1 ≤ ru)
    (hK : K = (R ^ 2 - 1) / 2) (hl0 : 0 < hl) (hrl0 : 0 < rl)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
    (hh1u : h1 ≤ h1u) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (hμl : μl ≤ h1 * (3 / 10) / (h1 * (R1 - 1) + K1))
    (hμu : h1 * (3 / 10) / (h1 * (R1 - 1) + K1) ≤ μu)
    (hlu : K1 / (h1 * (R1 - 1) + K1) ≤ lu)
    (hy1 : y1 ≤ y) (hy2 : y ≤ y2)
    (hnum : 0 ≤ y1 ∧ 0 ≤ μl ∧ 0 ≤ aL ∧
      aL ≤ hl + rl * (rl + 2) / 2 / (1 + rl - (1 - y2 ^ 2 / 2 + y2 ^ 4 / 24 - y2 ^ 6 / 720)) ∧
      0 < 1 + ru - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24) ∧
      hu + ru * (ru + 2) / 2 / (1 + ru - (1 - y1 ^ 2 / 2 + y1 ^ 4 / 24)) ≤ aU ∧
      y2 + aU ≤ zU ∧ zU ≤ 3.14 ∧ 0 < bL ∧
      bL ≤ hl + rl * (rl + 2) / 2 / (1 + rl - (1 - zU ^ 2 / 2 + zU ^ 4 / 24 - zU ^ 6 / 720)) ∧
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
      h1u * (1 - l / 2) ≤ aL - lu * ((w1U - μl * w1L ^ 3 / 3 + μu ^ 2 * w1U ^ 5 / 5 - μl ^ 3 * w1L ^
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
  obtain ⟨ha_lo, ha_hi, hb_lo, _hK0, ha0⟩ :=
    potLg_A_bounds h R K y hl hu rl ru y1 y2 aL aU zU bL hhl hhu hrl hru hK hl0 hrl0 hy1 hy2
      n0 n1 n2 n3 n4 n5 n7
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
  -- the `G` increment, compared with the reference parameters
  have hh1 : 0 < h1 := by
    have : 0 < t * h1 := by rw [← hth]; linarith
    exact pos_of_mul_pos_right this ht0.le
  have hr1 : 0 < R1 - 1 := by
    have : 0 < t * (R1 - 1) := by rw [← htr]; linarith
    exact pos_of_mul_pos_right this ht0.le
  have hy0 : 0 ≤ y := n0.trans hy1
  have hmono := potLg_G_mono h1 (R1 - 1) t y (y + a) hh1 hr1 ht0 ht1 (by linarith)
  rw [← hth, ← htr] at hmono
  have hG1 := potLg_G1_bound h1 R1 K1 y a h1u μl μu lu y1 aL (1 - l / 2) w1L w1U w2L w2U hh1 hh1u
    (by linarith) hK1 hμl hμu hlu hy1 ha_lo n0 nμ naL n11 n12 n11' n12' n14 n15 n14' n15' n16
    (by linarith) n18
  rw [potLg_lhs_eq h R K y hK]
  linarith

/-- Bounds on `h` and `r = R - 1` over the range `n₁ ≤ n ≤ n₂`. -/
lemma potLg_range (n n1 n2 : ℕ) (h1n : 1 ≤ n1) (hn1 : n1 ≤ n) (hn2 : n ≤ n2) (h R : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h) :
    2 * (2 - 1.41421357) * 3.141592 / (n2 : ℝ) ≤ h ∧
      h ≤ 2 * (2 - 1.41421356) * 3.141593 / (n1 : ℝ) ∧
      (6 * 1.41421356 - 8) * 3.141592 / (n2 : ℝ) ≤ R - 1 ∧
      R - 1 ≤ (6 * 1.41421357 - 8) * 3.141593 / (n1 : ℝ) := by
  obtain ⟨b1, b2, b3, b4⟩ := potLg_hr_bounds n (by omega) h R hh hR
  have p1 : (0 : ℝ) < n1 := by exact_mod_cast h1n
  have c1 : (n1 : ℝ) ≤ n := by exact_mod_cast hn1
  have c2 : (n : ℝ) ≤ n2 := by exact_mod_cast hn2
  have p : (0 : ℝ) < n := lt_of_lt_of_le p1 c1
  refine ⟨le_trans ?_ b1, le_trans b2 ?_, le_trans ?_ b3, le_trans b4 ?_⟩
  · exact div_le_div_of_nonneg_left (by norm_num) p c2
  · exact div_le_div_of_nonneg_left (by norm_num) p1 c1
  · exact div_le_div_of_nonneg_left (by norm_num) p c2
  · exact div_le_div_of_nonneg_left (by norm_num) p1 c1

/-- The reference parameters of the range: `h = t h₁`, `R - 1 = t (R₁ - 1)` with `t = n₁/n`. -/
lemma potLg_ref (n n1 : ℕ) (h1n : 1 ≤ n1) (hn1 : n1 ≤ n) (h R : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h) :
    ∃ t h1 R1 : ℝ, 0 < t ∧ t ≤ 1 ∧ h = t * h1 ∧ R - 1 = t * (R1 - 1) ∧
      h1 = 2 * (2 - Real.sqrt 2) * Real.pi / (n1 : ℝ) ∧
      R1 = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n1 : ℝ) - h1 := by
  have p1 : (0 : ℝ) < n1 := by exact_mod_cast h1n
  have c1 : (n1 : ℝ) ≤ n := by exact_mod_cast hn1
  have p : (0 : ℝ) < n := lt_of_lt_of_le p1 c1
  refine ⟨(n1 : ℝ) / n, 2 * (2 - Real.sqrt 2) * Real.pi / (n1 : ℝ),
    1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n1 : ℝ) - 2 * (2 - Real.sqrt 2) * Real.pi /
      (n1 : ℝ), div_pos p1 p, (div_le_one p).mpr c1, ?_, ?_, rfl, rfl⟩
  · rw [hh]; field_simp
  · rw [hR, hh]; field_simp; ring

/-- The range `41 ≤ n ≤ 43`: 6 `y`-boxes on `[0, 0.245]`. -/
lemma potLg_r41_43 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0855954401 ≤ h) (hhu : h ≤ 0.0897708576)
    (hrl : 0.0354547915 ≤ R - 1) (hru : R - 1 ≤ 0.0371843101) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0897708274 ≤ h1) (hh1u : h1 ≤ 0.0897708576) (hr1l : 0.0371842936 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0371843101) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0897708274 0.0897708576 0.0371842936 0.0371843101
      0.65345358 0.653454078 0.919005932
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0855954401 0.0354547915 0.0371843101 0.245 0.02986237 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.129 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0855954401 0.0897708576 0.0354547915 0.0371843101 0.0897708576
        0.65345358 0.653454078 0.919005932 0 0.129
        0.910097 1.108364 1.237364 0.136538 (-2.175336) 0.455048 0.455049 0.35813 0.358132
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.183 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0855954401 0.0897708576 0.0354547915 0.0371843101 0.0897708576
        0.65345358 0.653454078 0.919005932 0.129 0.183
        0.777474 0.922326 1.105326 0.147101 (-1.872467) 0.37248 0.372481 0.2975 0.297501
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.213 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0855954401 0.0897708576 0.0354547915 0.0371843101 0.0897708576
        0.65345358 0.653454078 0.919005932 0.183 0.213
        0.707146 0.792707 1.005707 0.157763 (-1.630915) 0.332254 0.332255 0.269469 0.26947
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.231 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0855954401 0.0897708576 0.0354547915 0.0371843101 0.0897708576
        0.65345358 0.653454078 0.919005932 0.213 0.231
        0.667426 0.723323 0.954323 0.164498 (-1.490569) 0.310114 0.310115 0.253864 0.253865
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.243 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0855954401 0.0897708576 0.0354547915 0.0371843101 0.0897708576
        0.65345358 0.653454078 0.919005932 0.231 0.243
        0.642142 0.683935 0.926935 0.168511 (-1.407605) 0.296373 0.296374 0.244162 0.244163
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0855954401 0.0897708576 0.0354547915 0.0371843101 0.0897708576
        0.65345358 0.653454078 0.919005932 0.243 0.245
        0.638025 0.658786 0.903786 0.172162 (-1.347081) 0.292875 0.292876 0.241026 0.241027
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb5 hY (by norm_num)

/-- The range `44 ≤ n ≤ 47`: 7 `y`-boxes on `[0, 0.241]`. -/
lemma potLg_r44_47 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0783107217 ≤ h) (hhu : h ≤ 0.0836501173)
    (hrl : 0.0324373625 ≤ R - 1) (hru : R - 1 ≤ 0.0346490162) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0836500891 ≤ h1) (hh1u : h1 ≤ 0.0836501173) (hr1l : 0.0346490008 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0346490162) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0836500891 0.0836501173 0.0346490008 0.0346490162
      0.657838755 0.657839258 0.924021781
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0783107217 0.0324373625 0.0346490162 0.241 0.02889994 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.126 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0783107217 0.0836501173 0.0324373625 0.0346490162 0.0836501173
        0.657838755 0.657839258 0.924021781 0 0.126
        0.894947 1.100975 1.226975 0.125707 (-2.270494) 0.447473 0.447474 0.35417 0.354171
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.177 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0783107217 0.0836501173 0.0324373625 0.0346490162 0.0836501173
        0.657838755 0.657839258 0.924021781 0.126 0.177
        0.764177 0.911555 1.088555 0.136271 (-1.94583) 0.366647 0.366648 0.294472 0.294474
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.204 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0783107217 0.0836501173 0.0324373625 0.0346490162 0.0836501173
        0.657838755 0.657839258 0.924021781 0.177 0.204
        0.698235 0.784813 0.988813 0.146589 (-1.69887) 0.328965 0.328966 0.26795 0.267951
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.222 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0783107217 0.0836501173 0.0324373625 0.0346490162 0.0836501173
        0.657838755 0.657839258 0.924021781 0.204 0.222
        0.656836 0.720093 0.942093 0.152493 (-1.565202) 0.306517 0.306518 0.252337 0.252338
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.231 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0783107217 0.0836501173 0.0324373625 0.0346490162 0.0836501173
        0.657838755 0.657839258 0.924021781 0.222 0.231
        0.637018 0.67918 0.91018 0.157011 (-1.473525) 0.295206 0.295207 0.243986 0.243987
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.237 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0783107217 0.0836501173 0.0324373625 0.0346490162 0.0836501173
        0.657838755 0.657839258 0.924021781 0.231 0.237
        0.624147 0.659517 0.896517 0.159081 (-1.429518) 0.288282 0.288283 0.239044 0.239045
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0783107217 0.0836501173 0.0324373625 0.0346490162 0.0836501173
        0.657838755 0.657839258 0.924021781 0.237 0.241
        0.615721 0.64672 0.88772 0.160459 (-1.400405) 0.283755 0.283756 0.235792 0.235793
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb6 hY (by norm_num)

/-- The range `48 ≤ n ≤ 51`: 5 `y`-boxes on `[0, 0.231]`. -/
lemma potLg_r48_51 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0721687043 ≤ h) (hhu : h ≤ 0.0766792742)
    (hrl : 0.0298932556 ≤ R - 1) (hru : R - 1 ≤ 0.0317615982) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0766792484 ≤ h1) (hh1u : h1 ≤ 0.0766792742) (hr1l : 0.0317615841 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0317615982) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0766792484 0.0766792742 0.0317615841 0.0317615982
      0.66290522 0.662905727 0.929816903
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0721687043 0.0298932556 0.0317615982 0.231 0.02656185 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.126 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0721687043 0.0766792742 0.0298932556 0.0317615982 0.0766792742
        0.66290522 0.662905727 0.929816903 0 0.126
        0.874375 1.092561 1.218561 0.116459 (-2.359583) 0.437187 0.437188 0.348799 0.3488
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1764 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0721687043 0.0766792742 0.0298932556 0.0317615982 0.0766792742
        0.66290522 0.662905727 0.929816903 0.126 0.1764
        0.740283 0.889649 1.066049 0.127701 (-1.992668) 0.355412 0.355413 0.288066 0.288067
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.2044 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0721687043 0.0766792742 0.0298932556 0.0317615982 0.0766792742
        0.66290522 0.662905727 0.929816903 0.1764 0.2044
        0.67047 0.759129 0.963529 0.138227 (-1.726397) 0.31631 0.316311 0.260431 0.260432
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.2212 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0721687043 0.0766792742 0.0298932556 0.0317615982 0.0766792742
        0.66290522 0.662905727 0.929816903 0.2044 0.2212
        0.631346 0.690352 0.911552 0.144859 (-1.57487) 0.294892 0.294893 0.245062 0.245063
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0721687043 0.0766792742 0.0298932556 0.0317615982 0.0766792742
        0.66290522 0.662905727 0.929816903 0.2212 0.231
        0.609585 0.651559 0.882559 0.149032 (-1.484583) 0.282967 0.282968 0.236331 0.236332
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb4 hY (by norm_num)

/-- The range `52 ≤ n ≤ 56`: 6 `y`-boxes on `[0, 0.225]`. -/
lemma potLg_r52_56 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.06572507 ≤ h) (hhu : h ≤ 0.0707808685)
    (hrl : 0.0272242149 ≤ R - 1) (hru : R - 1 ≤ 0.0293183984) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0707808446 ≤ h1) (hh1u : h1 ≤ 0.0707808685) (hr1l : 0.0293183853 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0293183984) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0707808446 0.0707808685 0.0293183853 0.0293183984
      0.667253581 0.667254095 0.934790646
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.06572507 0.0272242149 0.0293183984 0.225 0.02520571 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.1232 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.06572507 0.0707808685 0.0272242149 0.0293183984 0.0707808685
        0.667253581 0.667254095 0.934790646 0 0.1232
        0.858593 1.085441 1.208641 0.106725 (-2.468289) 0.429296 0.429297 0.344555 0.344556
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1708 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.06572507 0.0707808685 0.0272242149 0.0293183984 0.0707808685
        0.667253581 0.667254095 0.934790646 0.1232 0.1708
        0.72628 0.877011 1.047811 0.118008 (-2.068568) 0.349179 0.34918 0.284666 0.284667
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.196 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.06572507 0.0707808685 0.0272242149 0.0293183984 0.0707808685
        0.667253581 0.667254095 0.934790646 0.1708 0.196
        0.660814 0.748891 0.944891 0.12824 (-1.793475) 0.312553 0.312554 0.25851 0.258511
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.21 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.06572507 0.0707808685 0.0272242149 0.0293183984 0.0707808685
        0.667253581 0.667254095 0.934790646 0.196 0.21
        0.626671 0.68459 0.89459 0.134472 (-1.644878) 0.293767 0.293768 0.244871 0.244872
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.2184 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.06572507 0.0707808685 0.0272242149 0.0293183984 0.0707808685
        0.667253581 0.667254095 0.934790646 0.21 0.2184
        0.607023 0.650811 0.869211 0.138 (-1.563838) 0.283138 0.283139 0.237128 0.237129
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.06572507 0.0707808685 0.0272242149 0.0293183984 0.0707808685
        0.667253581 0.667254095 0.934790646 0.2184 0.225
        0.59204 0.631297 0.856297 0.139906 (-1.517531) 0.275376 0.275377 0.231594 0.231595
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb5 hY (by norm_num)

/-- The range `57 ≤ n ≤ 62`: 6 `y`-boxes on `[0, 0.218]`. -/
lemma potLg_r57_62 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0593645794 ≤ h) (hhu : h ≤ 0.0645720204)
    (hrl : 0.0245896135 ≤ R - 1) (hru : R - 1 ≤ 0.026746609) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0645719986 ≤ h1) (hh1u : h1 ≤ 0.0645720204) (hr1l : 0.0267465971 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.026746609) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0645719986 0.0645720204 0.0267465971 0.026746609
      0.671892866 0.671893382 0.940097148
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0593645794 0.0245896135 0.026746609 0.218 0.02366789 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.1188 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0593645794 0.0645720204 0.0245896135 0.026746609 0.0645720204
        0.671892866 0.671893382 0.940097148 0 0.1188
        0.846137 1.077946 1.196746 0.097119 (-2.591516) 0.423068 0.423069 0.341041 0.341042
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1674 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0593645794 0.0645720204 0.0245896135 0.026746609 0.0645720204
        0.671892866 0.671893382 0.940097148 0.1188 0.1674
        0.704763 0.866593 1.033993 0.107865 (-2.162618) 0.339608 0.339609 0.279506 0.279507
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1917 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0593645794 0.0645720204 0.0245896135 0.026746609 0.0645720204
        0.671892866 0.671893382 0.940097148 0.1674 0.1917
        0.639489 0.730113 0.921813 0.118599 (-1.851952) 0.303135 0.303136 0.252941 0.252943
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.2052 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0593645794 0.0645720204 0.0245896135 0.026746609 0.0645720204
        0.671892866 0.671893382 0.940097148 0.1917 0.2052
        0.605607 0.666024 0.871224 0.124747 (-1.69588) 0.284671 0.284672 0.239387 0.239388
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.2133 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0593645794 0.0645720204 0.0245896135 0.026746609 0.0645720204
        0.671892866 0.671893382 0.940097148 0.2052 0.2133
        0.586156 0.632484 0.845784 0.128231 (-1.611221) 0.274238 0.274239 0.231693 0.231694
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0593645794 0.0645720204 0.0245896135 0.026746609 0.0645720204
        0.671892866 0.671893382 0.940097148 0.2133 0.218
        0.575177 0.613145 0.831145 0.130369 (-1.560962) 0.268326 0.268327 0.227278 0.227279
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb5 hY (by norm_num)

/-- The range `63 ≤ n ≤ 69`: 6 `y`-boxes on `[0, 0.209]`. -/
lemma potLg_r63_69 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0533420858 ≤ h) (hhu : h ≤ 0.0584223042)
    (hrl : 0.022095015 ≤ R - 1) (hru : R - 1 ≤ 0.0241993129) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0584222845 ≤ h1) (hh1u : h1 ≤ 0.0584223042) (hr1l : 0.0241993021 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0241993129) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0584222845 0.0584223042 0.0241993021 0.0241993129
      0.676551999 0.676552521 0.945426355
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0533420858 0.022095015 0.0241993129 0.209 0.02176099 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.117 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0533420858 0.0584223042 0.022095015 0.0241993129 0.0584223042
        0.676551999 0.676552521 0.945426355 0 0.117
        0.825474 1.070522 1.187522 0.087803 (-2.731307) 0.412737 0.412737 0.335421 0.335422
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1638 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0533420858 0.0584223042 0.022095015 0.0241993129 0.0584223042
        0.676551999 0.676552521 0.945426355 0.117 0.1638
        0.682962 0.847575 1.011375 0.098799 (-2.24423) 0.329522 0.329523 0.273592 0.273593
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1872 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0533420858 0.0584223042 0.022095015 0.0241993129 0.0584223042
        0.676551999 0.676552521 0.945426355 0.1638 0.1872
        0.617948 0.710077 0.897277 0.109419 (-1.911285) 0.293591 0.293592 0.247169 0.24717
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.2002 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0533420858 0.0584223042 0.022095015 0.0241993129 0.0584223042
        0.676551999 0.676552521 0.945426355 0.1872 0.2002
        0.584363 0.646186 0.846386 0.115497 (-1.746573) 0.275457 0.275458 0.2337 0.233701
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.208 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0533420858 0.0584223042 0.022095015 0.0241993129 0.0584223042
        0.676551999 0.676552521 0.945426355 0.2002 0.208
        0.56513 0.612889 0.820889 0.118943 (-1.657777) 0.265222 0.265223 0.226057 0.226058
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0533420858 0.0584223042 0.022095015 0.0241993129 0.0584223042
        0.676551999 0.676552521 0.945426355 0.208 0.209
        0.562714 0.593731 0.802731 0.121583 (-1.600633) 0.263229 0.263231 0.224159 0.22416
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb5 hY (by norm_num)

/-- The range `70 ≤ n ≤ 78`: 7 `y`-boxes on `[0, 0.202]`. -/
lemma potLg_r70_78 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0471872297 ≤ h) (hhu : h ≤ 0.0525800737)
    (hrl : 0.0195455902 ≤ R - 1) (hru : R - 1 ≤ 0.0217793817) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.052580056 ≤ h1) (hh1u : h1 ≤ 0.0525800737) (hr1l : 0.0217793719 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0217793817) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.052580056 0.0525800737 0.0217793719 0.0217793817
      0.68103842 0.681038948 0.950558015
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0471872297 0.0195455902 0.0217793817 0.202 0.02033262 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.1125 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0471872297 0.0525800737 0.0195455902 0.0217793817 0.0525800737
        0.68103842 0.681038948 0.950558015 0 0.1125
        0.810189 1.06347 1.17597 0.078269 (-2.903344) 0.405094 0.405095 0.331089 0.33109
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.155 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0471872297 0.0525800737 0.0195455902 0.0217793817 0.0525800737
        0.68103842 0.681038948 0.950558015 0.1125 0.155
        0.673069 0.836065 0.991065 0.089022 (-2.36101) 0.325341 0.325342 0.271347 0.271348
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1775 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0471872297 0.0525800737 0.0195455902 0.0217793817 0.0525800737
        0.68103842 0.681038948 0.950558015 0.155 0.1775
        0.606973 0.704578 0.882078 0.098583 (-2.022477) 0.289476 0.289477 0.245157 0.245158
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.19 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0471872297 0.0525800737 0.0195455902 0.0217793817 0.0525800737
        0.68103842 0.681038948 0.950558015 0.1775 0.19
        0.572916 0.639827 0.829827 0.104469 (-1.846214) 0.271245 0.271246 0.231553 0.231554
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.1975 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0471872297 0.0525800737 0.0195455902 0.0217793817 0.0525800737
        0.68103842 0.681038948 0.950558015 0.19 0.1975
        0.553443 0.606107 0.803607 0.107834 (-1.751607) 0.260961 0.260962 0.223829 0.22383
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.2 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0471872297 0.0525800737 0.0195455902 0.0217793817 0.0525800737
        0.68103842 0.681038948 0.950558015 0.1975 0.2
        0.547113 0.586715 0.786715 0.110168 (-1.693182) 0.257256 0.257257 0.220809 0.22081
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0471872297 0.0525800737 0.0195455902 0.0217793817 0.0525800737
        0.68103842 0.681038948 0.950558015 0.2 0.202
        0.542108 0.580395 0.782395 0.110787 (-1.675517) 0.254711 0.254712 0.218932 0.218933
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb6 hY (by norm_num)

/-- The range `79 ≤ n ≤ 89`: 7 `y`-boxes on `[0, 0.193]`. -/
lemma potLg_r79_89 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0413551002 ≤ h) (hhu : h ≤ 0.0465899388)
    (hrl : 0.0171298431 ≤ R - 1) (hru : R - 1 ≤ 0.0192981863) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.046589923 ≤ h1) (hh1u : h1 ≤ 0.0465899388) (hr1l : 0.0192981777 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0192981863) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.046589923 0.0465899388 0.0192981777 0.0192981863
      0.685700627 0.685701159 0.955890739
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0413551002 0.0171298431 0.0192981863 0.193 0.01856668 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.1104 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0413551002 0.0465899388 0.0171298431 0.0192981863 0.0465899388
        0.685700627 0.685701159 0.955890739 0 0.1104
        0.785465 1.05624 1.16664 0.069043 (-3.107004) 0.392732 0.392733 0.324164 0.324165
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1512 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0413551002 0.0465899388 0.0171298431 0.0192981863 0.0465899388
        0.685700627 0.685701159 0.955890739 0.1104 0.1512
        0.646725 0.814113 0.965313 0.079919 (-2.47049) 0.313082 0.313083 0.263927 0.263928
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1728 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0413551002 0.0465899388 0.0171298431 0.0192981863 0.0465899388
        0.685700627 0.685701159 0.955890739 0.1512 0.1728
        0.580865 0.681114 0.853914 0.089332 (-2.099147) 0.277716 0.277717 0.23773 0.237731
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.1824 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0413551002 0.0465899388 0.0171298431 0.0192981863 0.0465899388
        0.685700627 0.685701159 0.955890739 0.1728 0.1824
        0.553729 0.61646 0.79886 0.09541 (-1.906322) 0.262859 0.26286 0.226193 0.226194
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.1872 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0413551002 0.0465899388 0.0171298431 0.0192981863 0.0465899388
        0.685700627 0.685701159 0.955890739 0.1824 0.1872
        0.540668 0.589529 0.776729 0.0982 (-1.823992) 0.255846 0.255847 0.220776 0.220777
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.192 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0413551002 0.0465899388 0.0171298431 0.0192981863 0.0465899388
        0.685700627 0.685701159 0.955890739 0.1872 0.192
        0.527946 0.576505 0.768505 0.099294 (-1.787107) 0.249522 0.249523 0.21615 0.216151
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0413551002 0.0465899388 0.0171298431 0.0192981863 0.0465899388
        0.685700627 0.685701159 0.955890739 0.192 0.193
        0.525338 0.563781 0.756781 0.100912 (-1.74502) 0.247833 0.247834 0.214661 0.214662
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb6 hY (by norm_num)

/-- The range `90 ≤ n ≤ 103`: 7 `y`-boxes on `[0, 0.183]`. -/
lemma potLg_r90_103 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0357340186 ≤ h) (hhu : h ≤ 0.0408956129)
    (hrl : 0.0148015149 ≤ R - 1) (hru : R - 1 ≤ 0.0169395191) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0408955991 ≤ h1) (hh1u : h1 ≤ 0.0408956129) (hr1l : 0.0169395115 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0169395191) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0408955991 0.0408956129 0.0169395115 0.0169395191
      0.690192171 0.690192708 0.961028256
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0357340186 0.0148015149 0.0169395191 0.183 0.01669777 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.1056 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0357340186 0.0408956129 0.0148015149 0.0169395191 0.0408956129
        0.690192171 0.690192708 0.961028256 0 0.1056
        0.767672 1.049366 1.154966 0.060141 (-3.354657) 0.383836 0.383836 0.318966 0.318968
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1452 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0357340186 0.0408956129 0.0148015149 0.0169395191 0.0408956129
        0.690192171 0.690192708 0.961028256 0.1056 0.1452
        0.624533 0.799802 0.945002 0.070485 (-2.623669) 0.303037 0.303038 0.257948 0.257949
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.165 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0357340186 0.0408956129 0.0148015149 0.0169395191 0.0408956129
        0.690192171 0.690192708 0.961028256 0.1452 0.165
        0.561082 0.662944 0.827944 0.079795 (-2.204048) 0.269061 0.269062 0.232325 0.232326
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.1738 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0357340186 0.0408956129 0.0148015149 0.0169395191 0.0408956129
        0.690192171 0.690192708 0.961028256 0.165 0.1738
        0.534986 0.600606 0.774406 0.085442 (-2.003092) 0.254936 0.254937 0.22126 0.221261
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.1782 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0357340186 0.0408956129 0.0148015149 0.0169395191 0.0408956129
        0.690192171 0.690192708 0.961028256 0.1738 0.1782
        0.522432 0.574661 0.752861 0.08804 (-1.917868) 0.248261 0.248262 0.216052 0.216053
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.1804 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0357340186 0.0408956129 0.0148015149 0.0169395191 0.0408956129
        0.690192171 0.690192708 0.961028256 0.1782 0.1804
        0.516278 0.562114 0.742514 0.089364 (-1.876069) 0.244991 0.244992 0.213488 0.213489
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0357340186 0.0408956129 0.0148015149 0.0169395191 0.0408956129
        0.690192171 0.690192708 0.961028256 0.1804 0.183
        0.50911 0.555949 0.738949 0.089832 (-1.857856) 0.241477 0.241478 0.2109 0.210901
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb6 hY (by norm_num)

/-- The range `104 ≤ n ≤ 121`: 7 `y`-boxes on `[0, 0.173]`. -/
lemma potLg_r104_121 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0304182142 ≤ h) (hhu : h ≤ 0.0353904343)
    (hrl : 0.0125996366 ≤ R - 1) (hru : R - 1 ≤ 0.0146591992) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0353904223 ≤ h1) (hh1u : h1 ≤ 0.0353904343) (hr1l : 0.0146591926 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0146591992) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0353904223 0.0353904343 0.0146591926 0.0146591992
      0.694590822 0.694591365 0.966059516
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0304182142 0.0125996366 0.0146591992 0.173 0.01492717 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.1008 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0304182142 0.0353904343 0.0125996366 0.0146591992 0.0353904343
        0.694590822 0.694591365 0.966059516 0 0.1008
        0.747733 1.042721 1.143521 0.05161 (-3.662623) 0.373866 0.373867 0.313075 0.313076
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1365 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0304182142 0.0353904343 0.0125996366 0.0146591992 0.0353904343
        0.694590822 0.694591365 0.966059516 0.1008 0.1365
        0.609334 0.783629 0.920129 0.061578 (-2.797842) 0.296256 0.296257 0.253889 0.25389
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1554 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0304182142 0.0353904343 0.0125996366 0.0146591992 0.0353904343
        0.694590822 0.694591365 0.966059516 0.1365 0.1554
        0.544781 0.651673 0.807073 0.069918 (-2.351002) 0.262224 0.262225 0.228229 0.22823
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.1638 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0304182142 0.0353904343 0.0125996366 0.0146591992 0.0353904343
        0.694590822 0.694591365 0.966059516 0.1554 0.1638
        0.518356 0.588253 0.752053 0.075329 (-2.127999) 0.248076 0.248077 0.217064 0.217065
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.168 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0304182142 0.0353904343 0.0125996366 0.0146591992 0.0353904343
        0.694590822 0.694591365 0.966059516 0.1638 0.168
        0.50567 0.561936 0.729936 0.077836 (-2.03431) 0.241392 0.241393 0.2118 0.211801
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.1701 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0304182142 0.0353904343 0.0125996366 0.0146591992 0.0353904343
        0.694590822 0.694591365 0.966059516 0.168 0.1701
        0.499458 0.549228 0.719328 0.079117 (-1.98855) 0.238121 0.238122 0.209212 0.209213
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0304182142 0.0353904343 0.0125996366 0.0146591992 0.0353904343
        0.694590822 0.694591365 0.966059516 0.1701 0.173
        0.491023 0.542987 0.715987 0.079532 (-1.96929) 0.23402 0.234021 0.206164 0.206165
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb6 hY (by norm_num)

/-- The range `122 ≤ n ≤ 145`: 8 `y`-boxes on `[0, 0.163]`. -/
lemma potLg_r122_145 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0253834753 ≤ h) (hhu : h ≤ 0.0301688948)
    (hrl : 0.0105141795 ≤ R - 1) (hru : R - 1 ≤ 0.0124963665) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0301688846 ≤ h1) (hh1u : h1 ≤ 0.0301688948) (hr1l : 0.0124963609 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0124963665) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0301688846 0.0301688948 0.0124963609 0.0124963665
      0.698814967 0.698815512 0.970891174
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0253834753 0.0105141795 0.0124963665 0.163 0.01325508 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.096 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0253834753 0.0301688948 0.0105141795 0.0124963665 0.0301688948
        0.698814967 0.698815512 0.970891174 0 0.096
        0.724484 1.036418 1.132418 0.043416 (-4.061703) 0.362242 0.362242 0.306103 0.306104
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.13 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0253834753 0.0301688948 0.0105141795 0.0124963665 0.0301688948
        0.698814967 0.698815512 0.970891174 0.096 0.13
        0.583071 0.765482 0.895482 0.052809 (-3.01228) 0.284148 0.284149 0.246249 0.24625
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.146 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0253834753 0.0301688948 0.0105141795 0.0124963665 0.0301688948
        0.698814967 0.698815512 0.970891174 0.13 0.146
        0.525044 0.630827 0.776827 0.060925 (-2.493037) 0.253483 0.253484 0.222536 0.222537
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.154 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0253834753 0.0301688948 0.0105141795 0.0124963665 0.0301688948
        0.698814967 0.698815512 0.970891174 0.146 0.154
        0.498315 0.573684 0.727684 0.065449 (-2.271527) 0.239501 0.239502 0.211522 0.211523
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.158 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0253834753 0.0301688948 0.0105141795 0.0124963665 0.0301688948
        0.698814967 0.698815512 0.970891174 0.154 0.158
        0.48552 0.546978 0.704978 0.067849 (-2.166833) 0.232819 0.23282 0.206198 0.206199
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.16 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0253834753 0.0301688948 0.0105141795 0.0124963665 0.0301688948
        0.698814967 0.698815512 0.970891174 0.158 0.16
        0.479263 0.534107 0.694107 0.069078 (-2.115987) 0.229553 0.229554 0.203581 0.203582
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  rcases le_total y 0.162 with hb7 | hb7
  · exact potLg_box h R K y t h1 R1 K1 0.0253834753 0.0301688948 0.0105141795 0.0124963665 0.0301688948
        0.698814967 0.698815512 0.970891174 0.16 0.162
        0.473099 0.527792 0.689792 0.069581 (-2.092961) 0.226506 0.226507 0.201243 0.201244
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb6 hb7 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0253834753 0.0301688948 0.0105141795 0.0124963665 0.0301688948
        0.698814967 0.698815512 0.970891174 0.162 0.163
        0.470051 0.521557 0.684557 0.070204 (-2.068148) 0.224916 0.224917 0.19996 0.199961
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb7 hY (by norm_num)

/-- The range `146 ≤ n ≤ 177`: 7 `y`-boxes on `[0, 0.152]`. -/
lemma potLg_r146_177 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0207943724 ≤ h) (hhu : h ≤ 0.0252096244)
    (hrl : 0.0086133109 ≤ R - 1) (hru : R - 1 ≤ 0.0104421693) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0252096159 ≤ h1) (hh1u : h1 ≤ 0.0252096244) (hr1l : 0.0104421646 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0104421693) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0252096159 0.0252096244 0.0104421646 0.0104421693
      0.702874785 0.702875335 0.975534875
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0207943724 0.0086133109 0.0104421693 0.152 0.01152975 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.0893 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0207943724 0.0252096244 0.0086133109 0.0104421693 0.0252096244
        0.702874785 0.702875335 0.975534875 0 0.0893
        0.707448 1.030431 1.119731 0.035897 (-4.575662) 0.353724 0.353724 0.300814 0.300815
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1216 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0207943724 0.0252096244 0.0086133109 0.0104421693 0.0252096244
        0.702874785 0.702875335 0.975534875 0.0893 0.1216
        0.561529 0.752795 0.874395 0.044354 (-3.300481) 0.274391 0.274392 0.240116 0.240117
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1368 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0207943724 0.0252096244 0.0086133109 0.0104421693 0.0252096244
        0.702874785 0.702875335 0.975534875 0.1216 0.1368
        0.502554 0.61404 0.75084 0.051967 (-2.683736) 0.243516 0.243517 0.215951 0.215952
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.1444 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0207943724 0.0252096244 0.0086133109 0.0104421693 0.0252096244
        0.702874785 0.702875335 0.975534875 0.1368 0.1444
        0.475578 0.555756 0.700156 0.056265 (-2.428399) 0.229522 0.229523 0.204772 0.204773
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.1482 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0207943724 0.0252096244 0.0086133109 0.0104421693 0.0252096244
        0.702874785 0.702875335 0.975534875 0.1444 0.1482
        0.462708 0.528655 0.676855 0.058557 (-2.309443) 0.222854 0.222855 0.199384 0.199385
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.1501 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0207943724 0.0252096244 0.0086133109 0.0104421693 0.0252096244
        0.702874785 0.702875335 0.975534875 0.1482 0.1501
        0.456425 0.515625 0.665725 0.059734 (-2.252051) 0.219602 0.219603 0.19674 0.196741
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0207943724 0.0252096244 0.0086133109 0.0104421693 0.0252096244
        0.702874785 0.702875335 0.975534875 0.1501 0.152
        0.450242 0.50924 0.66124 0.060225 (-2.226036) 0.216548 0.216549 0.194349 0.19435
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb6 hY (by norm_num)

/-- The range `178 ≤ n ≤ 221`: 8 `y`-boxes on `[0, 0.14]`. -/
lemma potLg_r178_221 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0166543163 ≤ h) (hhu : h ≤ 0.0206775571)
    (hrl : 0.0068984436 ≤ R - 1) (hru : R - 1 ≤ 0.0085649254) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0206775501 ≤ h1) (hh1u : h1 ≤ 0.0206775571) (hr1l : 0.0085649215 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0085649254) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0206775501 0.0206775571 0.0085649215 0.0085649254
      0.706626352 0.70662691 0.979825994
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0166543163 0.0068984436 0.0085649254 0.14 0.00978399 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.0833 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0166543163 0.0206775571 0.0068984436 0.0085649254 0.0206775571
        0.706626352 0.70662691 0.979825994 0 0.0833
        0.684444 1.024961 1.108261 0.028999 (-5.268617) 0.342222 0.342222 0.293623 0.293624
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1122 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0166543163 0.0206775571 0.0068984436 0.0085649254 0.0206775571
        0.706626352 0.70662691 0.979825994 0.0833 0.1122
        0.541612 0.73555 0.84775 0.036705 (-3.644485) 0.265276 0.265277 0.234187 0.234188
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1258 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0166543163 0.0206775571 0.0068984436 0.0085649254 0.0206775571
        0.706626352 0.70662691 0.979825994 0.1122 0.1258
        0.484346 0.599804 0.725604 0.043401 (-2.931465) 0.235554 0.235555 0.210698 0.210699
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.1326 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0166543163 0.0206775571 0.0068984436 0.0085649254 0.0206775571
        0.706626352 0.70662691 0.979825994 0.1258 0.1326
        0.458209 0.543022 0.675622 0.047205 (-2.643807) 0.222097 0.222098 0.199836 0.199837
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.136 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0166543163 0.0206775571 0.0068984436 0.0085649254 0.0206775571
        0.706626352 0.70662691 0.979825994 0.1326 0.136
        0.445748 0.516636 0.652636 0.049242 (-2.511449) 0.215689 0.21569 0.194603 0.194604
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.1377 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0166543163 0.0206775571 0.0068984436 0.0085649254 0.0206775571
        0.706626352 0.70662691 0.979825994 0.136 0.1377
        0.439667 0.50395 0.64165 0.050291 (-2.447964) 0.212564 0.212565 0.192036 0.192037
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  rcases le_total y 0.1394 with hb7 | hb7
  · exact potLg_box h R K y t h1 R1 K1 0.0166543163 0.0206775571 0.0068984436 0.0085649254 0.0206775571
        0.706626352 0.70662691 0.979825994 0.1377 0.1394
        0.433684 0.497734 0.637134 0.050738 (-2.41912) 0.20961 0.209611 0.189688 0.189689
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb6 hb7 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0166543163 0.0206775571 0.0068984436 0.0085649254 0.0206775571
        0.706626352 0.70662691 0.979825994 0.1394 0.14
        0.431595 0.491602 0.631602 0.051297 (-2.387808) 0.208502 0.208503 0.188747 0.188748
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb7 hY (by norm_num)

/-- The range `222 ≤ n ≤ 283`: 7 `y`-boxes on `[0, 0.128]`. -/
lemma potLg_r222_283 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0130056675 ≤ h) (hhu : h ≤ 0.0165793026)
    (hrl : 0.0053871238 ≤ R - 1) (hru : R - 1 ≤ 0.0068673726) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0165792969 ≤ h1) (hh1u : h1 ≤ 0.0165793026) (hr1l : 0.0068673695 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0068673726) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0165792969 0.0165793026 0.0068673695 0.0068673726
      0.710053467 0.71005403 0.983745995
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0130056675 0.0053871238 0.0068673726 0.128 0.00818081 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.0752 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0130056675 0.0165793026 0.0053871238 0.0068673726 0.0165793026
        0.710053467 0.71005403 0.983745995 0 0.0752
        0.670673 1.020013 1.095213 0.02287 (-6.220727) 0.335336 0.335337 0.289159 0.289161
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.1024 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0130056675 0.0165793026 0.0053871238 0.0068673726 0.0165793026
        0.710053467 0.71005403 0.983745995 0.0752 0.1024
        0.521374 0.727459 0.829859 0.029353 (-4.159465) 0.256093 0.256094 0.228216 0.228217
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1152 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0130056675 0.0165793026 0.0053871238 0.0068673726 0.0165793026
        0.710053467 0.71005403 0.983745995 0.1024 0.1152
        0.462568 0.585813 0.701013 0.0354 (-3.251931) 0.225805 0.225806 0.203979 0.20398
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.1216 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0130056675 0.0165793026 0.0053871238 0.0068673726 0.0165793026
        0.710053467 0.71005403 0.983745995 0.1152 0.1216
        0.435956 0.527189 0.648789 0.038903 (-2.898979) 0.212194 0.212195 0.192834 0.192835
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.1248 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0130056675 0.0165793026 0.0053871238 0.0068673726 0.0165793026
        0.710053467 0.71005403 0.983745995 0.1216 0.1248
        0.423322 0.500103 0.624903 0.040796 (-2.739632) 0.20574 0.205741 0.187485 0.187486
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.1264 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0130056675 0.0165793026 0.0053871238 0.0068673726 0.0165793026
        0.710053467 0.71005403 0.983745995 0.1248 0.1264
        0.417169 0.48712 0.61352 0.041774 (-2.663966) 0.202599 0.2026 0.184866 0.184867
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0130056675 0.0165793026 0.0053871238 0.0068673726 0.0165793026
        0.710053467 0.71005403 0.983745995 0.1264 0.128
        0.411123 0.480767 0.608767 0.042198 (-2.629605) 0.199614 0.199615 0.182445 0.182446
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb6 hY (by norm_num)

/-- The range `284 ≤ n ≤ 372`: 8 `y`-boxes on `[0, 0.116]`. -/
lemma potLg_r284_372 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0098940965 ≤ h) (hhu : h ≤ 0.0129598774)
    (hrl : 0.0040982689 ≤ R - 1) (hru : R - 1 ≤ 0.0053681575) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0129598729 ≤ h1) (hh1u : h1 ≤ 0.0129598774) (hr1l : 0.005368155 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0053681575) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0129598729 0.0129598774 0.005368155 0.0053681575
      0.713107921 0.7131085 0.987239748
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0098940965 0.0040982689 0.0053681575 0.116 0.00672045 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.0686 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0098940965 0.0129598774 0.0040982689 0.0053681575 0.0129598774
        0.713107921 0.7131085 0.987239748 0 0.0686
        0.646554 1.015644 1.084244 0.017547 (-7.572467) 0.323277 0.323277 0.281342 0.281343
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.0924 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0098940965 0.0129598774 0.0040982689 0.0053681575 0.0129598774
        0.713107921 0.7131085 0.987239748 0.0686 0.0924
        0.50088 0.710165 0.802565 0.023174 (-4.779339) 0.246591 0.246592 0.221714 0.221715
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.1036 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0098940965 0.0129598774 0.0040982689 0.0053681575 0.0129598774
        0.713107921 0.7131085 0.987239748 0.0924 0.1036
        0.444004 0.571666 0.675266 0.028263 (-3.665137) 0.217496 0.217497 0.198169 0.19817
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.1092 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0098940965 0.0129598774 0.0040982689 0.0053681575 0.0129598774
        0.713107921 0.7131085 0.987239748 0.1036 0.1092
        0.418328 0.514605 0.623805 0.031234 (-3.24359) 0.20444 0.204441 0.187354 0.187355
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.112 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0098940965 0.0129598774 0.0040982689 0.0053681575 0.0129598774
        0.713107921 0.7131085 0.987239748 0.1092 0.112
        0.406148 0.488261 0.600261 0.032847 (-3.056032) 0.198253 0.198254 0.182168 0.182169
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.1134 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0098940965 0.0129598774 0.0040982689 0.0053681575 0.0129598774
        0.713107921 0.7131085 0.987239748 0.112 0.1134
        0.400218 0.475634 0.589034 0.033684 (-2.967562) 0.195242 0.195243 0.17963 0.179631
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  rcases le_total y 0.1148 with hb7 | hb7
  · exact potLg_box h R K y t h1 R1 K1 0.0098940965 0.0129598774 0.0040982689 0.0053681575 0.0129598774
        0.713107921 0.7131085 0.987239748 0.1134 0.1148
        0.394393 0.469456 0.584256 0.034054 (-2.927315) 0.192364 0.192365 0.177259 0.17726
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb6 hb7 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0098940965 0.0129598774 0.0040982689 0.0053681575 0.0129598774
        0.713107921 0.7131085 0.987239748 0.1148 0.116
        0.389482 0.463368 0.579368 0.034442 (-2.887105) 0.189928 0.189929 0.175235 0.175236
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb7 hY (by norm_num)

/-- The range `373 ≤ n ≤ 506`: 8 `y`-boxes on `[0, 0.103]`. -/
lemma potLg_r373_506 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0072739207 ≤ h) (hhu : h ≤ 0.0098675742)
    (hrl : 0.0030129565 ≤ R - 1) (hru : R - 1 ≤ 0.0040872835) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0098675708 ≤ h1) (hh1u : h1 ≤ 0.0098675742) (hr1l : 0.0040872816 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0040872835) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0098675708 0.0098675742 0.0040872816 0.0040872835
      0.715738428 0.715739007 0.990248581
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0072739207 0.0030129565 0.0040872835 0.103 0.00529981 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.06 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0072739207 0.0098675742 0.0030129565 0.0040872835 0.0098675742
        0.715738428 0.715739007 0.990248581 0 0.06
        0.634296 1.011912 1.071912 0.013025 (-9.573892) 0.317148 0.317148 0.277231 0.277232
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  rcases le_total y 0.0804 with hb2 | hb2
  · exact potLg_box h R K y t h1 R1 K1 0.0072739207 0.0098675742 0.0030129565 0.0040872835 0.0098675742
        0.715738428 0.715739007 0.990248581 0.06 0.0804
        0.490591 0.705607 0.786007 0.017456 (-5.792351) 0.242121 0.242122 0.218953 0.218954
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb1 hb2 (by norm_num)
  rcases le_total y 0.0912 with hb3 | hb3
  · exact potLg_box h R K y t h1 R1 K1 0.0072739207 0.0098675742 0.0030129565 0.0040872835 0.0098675742
        0.715738428 0.715739007 0.990248581 0.0804 0.0912
        0.428194 0.569563 0.660763 0.021408 (-4.35364) 0.210529 0.21053 0.193367 0.193368
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb2 hb3 (by norm_num)
  rcases le_total y 0.0972 with hb4 | hb4
  · exact potLg_box h R K y t h1 R1 K1 0.0072739207 0.0098675742 0.0030129565 0.0040872835 0.0098675742
        0.715738428 0.715739007 0.990248581 0.0912 0.0972
        0.397476 0.506723 0.603923 0.024047 (-3.758043) 0.195046 0.195047 0.180439 0.18044
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb3 hb4 (by norm_num)
  rcases le_total y 0.0996 with hb5 | hb5
  · exact potLg_box h R K y t h1 R1 K1 0.0072739207 0.0098675742 0.0030129565 0.0040872835 0.0098675742
        0.715738428 0.715739007 0.990248581 0.0972 0.0996
        0.385931 0.474886 0.574486 0.025724 (-3.468842) 0.189147 0.189148 0.175369 0.17537
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb4 hb5 (by norm_num)
  rcases le_total y 0.1008 with hb6 | hb6
  · exact potLg_box h R K y t h1 R1 K1 0.0072739207 0.0098675742 0.0030129565 0.0040872835 0.0098675742
        0.715738428 0.715739007 0.990248581 0.0996 0.1008
        0.380311 0.462762 0.563562 0.026413 (-3.362801) 0.186307 0.186308 0.172942 0.172943
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb5 hb6 (by norm_num)
  rcases le_total y 0.102 with hb7 | hb7
  · exact potLg_box h R K y t h1 R1 K1 0.0072739207 0.0098675742 0.0030129565 0.0040872835 0.0098675742
        0.715738428 0.715739007 0.990248581 0.1008 0.102
        0.374792 0.456829 0.558829 0.026724 (-3.314388) 0.183578 0.183579 0.170654 0.170655
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hb6 hb7 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0072739207 0.0098675742 0.0030129565 0.0040872835 0.0098675742
        0.715738428 0.715739007 0.990248581 0.102 0.103
        0.370269 0.450981 0.553981 0.02705 (-3.266127) 0.181333 0.181334 0.168755 0.168756
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb7 hY (by norm_num)

/-- The range `507 ≤ n ≤ 599`: 2 `y`-boxes on `[0, 0.083]`. -/
lemma potLg_r507_599 (h R K y t h1 R1 K1 : ℝ) (hhl : 0.0061445808 ≤ h) (hhu : h ≤ 0.0072595763)
    (hrl : 0.0025451686 ≤ R - 1) (hru : R - 1 ≤ 0.0030070153) (hK : K = (R ^ 2 - 1) / 2)
    (hh1l : 0.0072595738 ≤ h1) (hh1u : h1 ≤ 0.0072595763) (hr1l : 0.0030070138 ≤ R1 - 1)
    (hr1u : R1 - 1 ≤ 0.0030070153) (hK1 : K1 = (R1 ^ 2 - 1) / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hth : h = t * h1) (htr : R - 1 = t * (R1 - 1))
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
  obtain ⟨hμl, hμu, hlu⟩ := potLg_mu_lam h1 R1 K1 0.0072595738 0.0072595763 0.0030070138 0.0030070153
      0.717972089 0.717972694 0.99280349
    hh1l hh1u hr1l hr1u hK1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hY := potLg_arc h R K y 0.0061445808 0.0025451686 0.0030070153 0.083 0.00344252 hhl hrl hru
    hK (by norm_num) (by norm_num) hyπ hq (by norm_num)
  rcases le_total y 0.06 with hb1 | hb1
  · exact potLg_box h R K y t h1 R1 K1 0.0061445808 0.0072595763 0.0025451686 0.0030070153 0.0072595763
        0.717972089 0.717972694 0.99280349 0 0.06
        0.592709 1.008764 1.068764 0.011032 (-10.958001) 0.296354 0.296355 0.263165 0.263166
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
        hy0 hb1 (by norm_num)
  exact potLg_box h R K y t h1 R1 K1 0.0061445808 0.0072595763 0.0025451686 0.0030070153 0.0072595763
        0.717972089 0.717972694 0.99280349 0.06 0.083
        0.431752 0.633818 0.716818 0.016393 (-5.611458) 0.21334 0.213341 0.196715 0.196716
        hhl hhu hrl hru hK (by norm_num) (by norm_num) ht0 ht1 hth htr hh1u hK1 hμl hμu hlu
    hb1 hY (by norm_num)

/-- **The elementary inequality** for `41 ≤ n ≤ 599`. -/
theorem pot_step_before_elementary_large (n : ℕ) (hn : 41 ≤ n) (hn' : n ≤ 599) (h R K y : ℝ)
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
  have hn1 : (1 : ℕ) ≤ n := by omega
  rcases le_or_gt n 43 with hc0 | hc0
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 41 43 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 41 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 41 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r41_43 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 47 with hc1 | hc1
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 44 47 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 44 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 44 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r44_47 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 51 with hc2 | hc2
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 48 51 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 48 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 48 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r48_51 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 56 with hc3 | hc3
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 52 56 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 52 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 52 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r52_56 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 62 with hc4 | hc4
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 57 62 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 57 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 57 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r57_62 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 69 with hc5 | hc5
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 63 69 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 63 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 63 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r63_69 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 78 with hc6 | hc6
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 70 78 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 70 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 70 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r70_78 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 89 with hc7 | hc7
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 79 89 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 79 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 79 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r79_89 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 103 with hc8 | hc8
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 90 103 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 90 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 90 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r90_103 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 121 with hc9 | hc9
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 104 121 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 104 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 104 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r104_121 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 145 with hc10 | hc10
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 122 145 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 122 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 122 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r122_145 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 177 with hc11 | hc11
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 146 177 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 146 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 146 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r146_177 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 221 with hc12 | hc12
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 178 221 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 178 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 178 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r178_221 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 283 with hc13 | hc13
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 222 283 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 222 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 222 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r222_283 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 372 with hc14 | hc14
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 284 372 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 284 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 284 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r284_372 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  rcases le_or_gt n 506 with hc15 | hc15
  · obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 373 506 (by norm_num) (by omega) (by omega) h R hh hR
    obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 373 (by norm_num) (by omega) h R hh hR
    obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 373 (by norm_num) h1 R1 hh1 hR1
    exact potLg_r373_506 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
      (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
      (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
      (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq
  obtain ⟨b1, b2, b3, b4⟩ := potLg_range n 507 599 (by norm_num) (by omega) (by omega) h R hh hR
  obtain ⟨t, h1, R1, ht0, ht1, hth, htr, hh1, hR1⟩ := potLg_ref n 507 (by norm_num) (by omega) h R hh hR
  obtain ⟨c1, c2, c3, c4⟩ := potLg_hr_bounds 507 (by norm_num) h1 R1 hh1 hR1
  exact potLg_r507_599 h R K y t h1 R1 ((R1 ^ 2 - 1) / 2) (le_trans (by norm_num) b1)
    (le_trans b2 (by norm_num)) (le_trans (by norm_num) b3) (le_trans b4 (by norm_num)) hK
    (le_trans (by norm_num) c1) (le_trans c2 (by norm_num)) (le_trans (by norm_num) c3)
    (le_trans c4 (by norm_num)) rfl ht0 ht1 hth htr hy0 hyπ hq

end MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper
