module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Shared fact: `cos (u π / n) < cos (π / n)` for `3 ≤ |u| ≤ 2 n - 3`

Source: Flocchini2017Uniform arXiv, Lemmas 5.2.x and 5.3.4–5.3.6 (vertex projections of a regular
polygon). Previously proved separately as `chsf_cos_lt` (AsyncCircleLookCentralHalfInvSafe) and
`hdpr_cos_lt` (AsyncCircleLookHalfDiskOuterPreRegular); cleanup task #6639.

| Source | Lean name | Status |
| --- | --- | --- |
| Helper: cosine of a far polygon vertex | `ucf_cos_lt_cos_pi_div` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- For real `n` and `u` with `0 < n` and `3 ≤ |u| ≤ 2 n - 3`, `Real.cos (u * π / n) < Real.cos (π / n)`. -/
theorem ucf_cos_lt_cos_pi_div {n u : ℝ} (hn : 0 < n) (h1 : 3 ≤ |u|) (h2 : |u| ≤ 2 * n - 3) :
    Real.cos (u * Real.pi / n) < Real.cos (Real.pi / n) := by
  have hpi := Real.pi_pos
  have e : Real.cos (u * Real.pi / n) = Real.cos (|u| * Real.pi / n) := by
    rw [← Real.cos_abs (u * Real.pi / n), abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hn]
  rw [e]
  have h0 : 0 ≤ Real.pi / n := by positivity
  rcases le_or_gt |u| n with h | h
  · refine Real.cos_lt_cos_of_nonneg_of_le_pi h0 ?_ ?_
    · rw [div_le_iff₀ hn]; nlinarith
    · rw [div_lt_div_iff_of_pos_right hn]; nlinarith
  · rw [← Real.cos_two_pi_sub]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi h0 ?_ ?_
    · have : Real.pi ≤ |u| * Real.pi / n := by rw [le_div_iff₀ hn]; nlinarith
      linarith
    · have : |u| * Real.pi / n ≤ 2 * Real.pi - 3 * Real.pi / n := by
        rw [div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']; nlinarith
      have : Real.pi / n < 3 * Real.pi / n := by rw [div_lt_div_iff_of_pos_right hn]; linarith
      linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
