module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Shared helper: a cosine estimate away from `π / n`

Cleanup #6655: the same proof appeared as `coRadial_cos_lt` in
`AsyncCircleCoRadialInvariant` and as `cos_lt_aux` in `AsyncPreRegularSED3`
(identical statement and proof, both under `open Real in`). Neither file
imports the other, so the proof lives here once; both names remain as thin
applications with their statements unchanged.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `cos (u π / n) < cos (π / n)` for `3 ≤ |u| ≤ 2n - 3` | `dupCoradial_cos_lt` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Real in
/-- `cos (u π / n) < cos (π / n)` for `3 ≤ |u| ≤ 2n - 3`. -/
theorem dupCoradial_cos_lt {n u : ℝ} (hn : 0 < n) (h1 : 3 ≤ |u|) (h2 : |u| ≤ 2 * n - 3) :
    cos (u * π / n) < cos (π / n) := by
  have hpi := pi_pos
  have e : cos (u * π / n) = cos (|u| * π / n) := by
    rw [← cos_abs (u * π / n), abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hn]
  rw [e]
  have h0 : 0 ≤ π / n := by positivity
  rcases le_or_gt |u| n with h | h
  · refine cos_lt_cos_of_nonneg_of_le_pi h0 ?_ ?_
    · rw [div_le_iff₀ hn]; nlinarith
    · rw [div_lt_div_iff_of_pos_right hn]; nlinarith
  · rw [← cos_two_pi_sub]
    refine cos_lt_cos_of_nonneg_of_le_pi h0 ?_ ?_
    · have : π ≤ |u| * π / n := by rw [le_div_iff₀ hn]; nlinarith
      linarith
    · have : |u| * π / n ≤ 2 * π - 3 * π / n := by
        rw [div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']; nlinarith
      have : π / n < 3 * π / n := by rw [div_lt_div_iff_of_pos_right hn]; linarith
      linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
