module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import MobilityMatters.Survey.Evacuation.Rows.DiskPriorityPotentialLeftBoundTools

@[expose] public section

/-!
# Shared helpers of the potential step (Evacuation disk-priority, `11 ≤ n ≤ 599`)

Hub task 6600 deduplicates four helpers that
`Rows/DiskPriorityPotentialLeftBoundLarge.lean` (`potLg_*`) and
`Rows/DiskPriorityPotentialLeftBoundMid.lean` (`potMid_*`) proved with identical statements and
proofs; the old names there are now one-line applications of the lemmas below. No survey claim.

| source | Lean name | status |
| --- | --- | --- |
| `arctan` is 1-Lipschitz on `[0, ∞)` | `potlg_arctan_sub_le` | PROVED |
| termwise bound of the degree-9 Taylor polynomial on a box | `potlg_T_le` | PROVED |
| bounds on `μ = F/E` and `λ = K/E` | `potlg_mu_lam` | PROVED |
| the arc `q(cos y) ≤ 0` ends before `Y0` | `potlg_arc` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.Shared

open MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper in
/-- `arctan` is `1`-Lipschitz on `[0, ∞)` (from the subtraction formula). -/
lemma potlg_arctan_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.arctan v - Real.arctan u ≤ v - u := by
  rw [arctan_sub_eq_of_nonneg hu (hu.trans huv)]
  have h1 : 0 ≤ (v - u) / (1 + u * v) := by
    apply div_nonneg (by linarith); nlinarith
  refine (Real.arctan_le_self h1).trans ?_
  apply div_le_self (by linarith); nlinarith [mul_nonneg hu (hu.trans huv)]
open MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper in
/-- The Taylor polynomial `T(w, μ)` is bounded on a box (termwise). -/
lemma potlg_T_le {w μ wL wU μl μu : ℝ} (hw : wL ≤ w) (hw' : w ≤ wU) (hwL : 0 ≤ wL)
    (hμ : μl ≤ μ) (hμ' : μ ≤ μu) (hμl : 0 ≤ μl) :
    w - μ * w ^ 3 / 3 + μ ^ 2 * w ^ 5 / 5 - μ ^ 3 * w ^ 7 / 7 + μ ^ 4 * w ^ 9 / 9 ≤
      wU - μl * wL ^ 3 / 3 + μu ^ 2 * wU ^ 5 / 5 - μl ^ 3 * wL ^ 7 / 7 +
        μu ^ 4 * wU ^ 9 / 9 := by
  have hw0 : 0 ≤ w := hwL.trans hw
  have hμ0 : 0 ≤ μ := hμl.trans hμ
  have t1 : μl * wL ^ 3 ≤ μ * w ^ 3 := by gcongr
  have t2 : μ ^ 2 * w ^ 5 ≤ μu ^ 2 * wU ^ 5 := by gcongr
  have t3 : μl ^ 3 * wL ^ 7 ≤ μ ^ 3 * w ^ 7 := by gcongr
  have t4 : μ ^ 4 * w ^ 9 ≤ μu ^ 4 * wU ^ 9 := by gcongr
  linarith
open MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper in
/-- Bounds on `μ = F/E` and `λ = K/E`. -/
lemma potlg_mu_lam (h R K hl hu rl ru μl μu lu : ℝ) (hhl : hl ≤ h) (hhu : h ≤ hu)
    (hrl : rl ≤ R - 1) (hru : R - 1 ≤ ru) (hK : K = (R ^ 2 - 1) / 2) (hl0 : 0 < hl)
    (hrl0 : 0 < rl)
    (n1 : 0 ≤ μl) (n2 : μl * (ru * (ru + 2) / 2) ≤ hl * (3 / 10 - μl * ru))
    (n3 : 0 ≤ 3 / 10 - μl * ru) (n4 : hu * (3 / 10 - μu * rl) ≤ μu * (rl * (rl + 2) / 2))
    (n5 : 0 ≤ μu) (n6 : (ru + 2) / 2 * (1 - lu) ≤ lu * hl) (n7 : lu ≤ 1) (n8 : 0 ≤ lu) :
    μl ≤ h * (3 / 10) / (h * (R - 1) + K) ∧ h * (3 / 10) / (h * (R - 1) + K) ≤ μu ∧
      K / (h * (R - 1) + K) ≤ lu := by
  set r := R - 1 with hr
  have hKr : K = r * (r + 2) / 2 := by rw [hK, hr]; ring
  have hr0 : 0 < r := by linarith
  have hh0 : 0 < h := by linarith
  have hE : 0 < h * r + K := by rw [hKr]; positivity
  have hKu : K ≤ ru * (ru + 2) / 2 := by rw [hKr]; nlinarith
  have hKl : rl * (rl + 2) / 2 ≤ K := by rw [hKr]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hE]
    have a1 : μl * (h * r) ≤ μl * (h * ru) := by
      apply mul_le_mul_of_nonneg_left _ n1; nlinarith
    have a2 : μl * K ≤ μl * (ru * (ru + 2) / 2) := mul_le_mul_of_nonneg_left hKu n1
    have a3 : hl * (3 / 10 - μl * ru) ≤ h * (3 / 10 - μl * ru) :=
      mul_le_mul_of_nonneg_right hhl n3
    nlinarith
  · rw [div_le_iff₀ hE]
    have a1 : μu * (h * rl) ≤ μu * (h * r) := by
      apply mul_le_mul_of_nonneg_left _ n5; nlinarith
    have a2 : μu * (rl * (rl + 2) / 2) ≤ μu * K := mul_le_mul_of_nonneg_left hKl n5
    rcases le_total 0 (3 / 10 - μu * rl) with hc | hc
    · have a3 : h * (3 / 10 - μu * rl) ≤ hu * (3 / 10 - μu * rl) :=
        mul_le_mul_of_nonneg_right hhu hc
      nlinarith
    · have a3 : h * (3 / 10 - μu * rl) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh0.le hc
      nlinarith [mul_nonneg n5 (by positivity : (0 : ℝ) ≤ rl * (rl + 2) / 2)]
  · rw [div_le_iff₀ hE, hKr]
    have a1 : (r + 2) / 2 * (1 - lu) ≤ (ru + 2) / 2 * (1 - lu) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a2 : lu * hl ≤ lu * h := mul_le_mul_of_nonneg_left hhl n8
    nlinarith [mul_le_mul_of_nonneg_left (a1.trans (n6.trans a2)) hr0.le]

open MobilityMatters.Survey.Evacuation.RowsDiskPriority.Upper in
/-- The arc `q(cos y) ≤ 0` ends before `Y0`: with `s0 ≤ 1 - (1 - Y0²/2 + Y0⁴/24)`,
`2q` at `1 - s0` is positive (interval bounds in `h`, `r`) and increasing in `s = 1 - cos y`. -/
lemma potlg_arc (h R K y hl rl ru Y0 s0 : ℝ) (hhl : hl ≤ h) (hrl : rl ≤ R - 1)
    (hru : R - 1 ≤ ru) (hK : K = (R ^ 2 - 1) / 2) (hl0 : 0 < hl) (hrl0 : 0 < rl)
    (hyπ : y ≤ Real.pi)
    (hq : h * Real.cos y ^ 3 - (R * (h * R + K) + 2 * h) * Real.cos y +
        (2 * (h * R + K) - K) ≤ 0)
    (hnum : 0 ≤ Y0 ∧ Y0 ≤ 3 ∧ 0 ≤ s0 ∧ s0 ≤ Y0 ^ 2 / 2 - Y0 ^ 4 / 24 ∧ s0 ≤ 1 ∧
      0 ≤ (2 * s0 - 2) * ru ^ 2 + 4 * s0 * rl + 2 * s0 ^ 2 * (3 - s0) ∧
      0 < hl * ((2 * s0 - 2) * ru ^ 2 + 4 * s0 * rl + 2 * s0 ^ 2 * (3 - s0)) +
        (-ru ^ 3 - 2 * ru ^ 2 + s0 * (rl ^ 3 + 3 * rl ^ 2 + 2 * rl))) :
    y ≤ Y0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hnum
  by_contra hcon
  push Not at hcon
  have hc : Real.cos y < Real.cos Y0 := Real.cos_lt_cos_of_nonneg_of_le_pi n1 hyπ hcon
  have hc4 := cos_le_taylor4 Y0
  have hcm := Real.neg_one_le_cos y
  set r := R - 1 with hr
  set s := 1 - Real.cos y with hs
  have hr0 : 0 < r := by linarith
  have hh0 : 0 < h := by linarith
  have hss0 : s0 < s := by rw [hs]; linarith
  have hs2 : s ≤ 2 := by rw [hs]; linarith
  have hcs : Real.cos y = 1 - s := by rw [hs]; ring
  have hR' : R = 1 + r := by rw [hr]; ring
  rw [hcs, hK, hR'] at hq
  have key : 2 * (h * (1 - s) ^ 3 - ((1 + r) * (h * (1 + r) + ((1 + r) ^ 2 - 1) / 2) + 2 * h) *
      (1 - s) + (2 * (h * (1 + r) + ((1 + r) ^ 2 - 1) / 2) - ((1 + r) ^ 2 - 1) / 2)) =
      h * (-2 * r ^ 2 + s * (2 * r ^ 2 + 4 * r) + 2 * s ^ 2 * (3 - s)) +
        (-r ^ 3 - 2 * r ^ 2 + s * (r ^ 3 + 3 * r ^ 2 + 2 * r)) := by ring
  -- monotone in s
  have g1 : s0 ^ 2 * (3 - s0) ≤ s ^ 2 * (3 - s) := by
    have hfac : 0 ≤ 3 * (s + s0) - (s ^ 2 + s * s0 + s0 ^ 2) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - s) (by linarith : (0 : ℝ) ≤ s),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - s0) n3, sq_nonneg (s - s0)]
    have e : s ^ 2 * (3 - s) - s0 ^ 2 * (3 - s0) =
        (s - s0) * (3 * (s + s0) - (s ^ 2 + s * s0 + s0 ^ 2)) := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - s0) hfac]
  have g2 : s0 * (2 * r ^ 2 + 4 * r) ≤ s * (2 * r ^ 2 + 4 * r) :=
    mul_le_mul_of_nonneg_right hss0.le (by positivity)
  have g3 : s0 * (r ^ 3 + 3 * r ^ 2 + 2 * r) ≤ s * (r ^ 3 + 3 * r ^ 2 + 2 * r) :=
    mul_le_mul_of_nonneg_right hss0.le (by positivity)
  -- value at s0
  have p1 : (2 * s0 - 2) * ru ^ 2 + 4 * s0 * rl + 2 * s0 ^ 2 * (3 - s0) ≤
      -2 * r ^ 2 + s0 * (2 * r ^ 2 + 4 * r) + 2 * s0 ^ 2 * (3 - s0) := by
    have a1 : (2 * s0 - 2) * ru ^ 2 ≤ (2 * s0 - 2) * r ^ 2 :=
      mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hr0.le hru 2) (by linarith)
    have a2 : 4 * s0 * rl ≤ 4 * s0 * r := mul_le_mul_of_nonneg_left hrl (by linarith)
    nlinarith
  have p0 : -ru ^ 3 - 2 * ru ^ 2 + s0 * (rl ^ 3 + 3 * rl ^ 2 + 2 * rl) ≤
      -r ^ 3 - 2 * r ^ 2 + s0 * (r ^ 3 + 3 * r ^ 2 + 2 * r) := by
    have a1 : r ^ 3 ≤ ru ^ 3 := pow_le_pow_left₀ hr0.le hru 3
    have a2 : r ^ 2 ≤ ru ^ 2 := pow_le_pow_left₀ hr0.le hru 2
    have a3 : rl ^ 3 + 3 * rl ^ 2 + 2 * rl ≤ r ^ 3 + 3 * r ^ 2 + 2 * r := by
      have := pow_le_pow_left₀ hrl0.le hrl 3
      have := pow_le_pow_left₀ hrl0.le hrl 2
      linarith
    linarith [mul_le_mul_of_nonneg_left a3 n3]
  have p2 : hl * ((2 * s0 - 2) * ru ^ 2 + 4 * s0 * rl + 2 * s0 ^ 2 * (3 - s0)) ≤
      h * (-2 * r ^ 2 + s0 * (2 * r ^ 2 + 4 * r) + 2 * s0 ^ 2 * (3 - s0)) :=
    mul_le_mul hhl p1 n6 hh0.le
  linarith [mul_le_mul_of_nonneg_left g1 hh0.le, mul_le_mul_of_nonneg_left g2 hh0.le]

end MobilityMatters.Survey.Evacuation.Shared
