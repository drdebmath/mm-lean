module

public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Shared bounds on `h` and `r = R - 1` from `π` and `√2` (potential step, Evacuation disk-priority)

| source | Lean name | status |
| --- | --- | --- |
| `h = 2(2-√2)π/n`, `R - 1 = (6√2-8)π/n` enclosed by decimals (hub task 5066, deduplicates `potLg_hr_bounds` and `potMid_hr_bounds`) | `potlg_hr_bounds` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.Shared

/-- Bounds on `h` and `r = R - 1` from `π` and `√2`. -/
lemma potlg_hr_bounds (n : ℕ) (hn : 1 ≤ n) (h R : ℝ)
    (hh : h = 2 * (2 - Real.sqrt 2) * Real.pi / (n : ℝ))
    (hR : R = 1 + (4 : ℝ) * (Real.sqrt 2 - 1) * Real.pi / (n : ℝ) - h) :
    2 * (2 - 1.41421357) * 3.141592 / (n : ℝ) ≤ h ∧
      h ≤ 2 * (2 - 1.41421356) * 3.141593 / (n : ℝ) ∧
      (6 * 1.41421356 - 8) * 3.141592 / (n : ℝ) ≤ R - 1 ∧
      R - 1 ≤ (6 * 1.41421357 - 8) * 3.141593 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs2lo : (1.41421356 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2hi : Real.sqrt 2 < 1.41421357 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hr : R - 1 = (6 * Real.sqrt 2 - 8) * Real.pi / (n : ℝ) := by
    rw [hR, hh]; ring
  rw [hr, hh]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply div_le_div_of_nonneg_right _ hn0.le
  · apply mul_le_mul (by linarith) hp1.le (by norm_num) (by linarith)
  · apply mul_le_mul (by linarith) hp2.le (by positivity) (by norm_num)
  · apply mul_le_mul (by linarith) hp1.le (by norm_num) (by linarith)
  · apply mul_le_mul (by linarith) hp2.le (by positivity) (by norm_num)

end MobilityMatters.Survey.Evacuation.Shared
