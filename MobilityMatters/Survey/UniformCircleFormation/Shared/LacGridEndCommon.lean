module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfstepSymmetry

@[expose] public section

/-!
# Quarter end of the half-step grid

Helper for Flocchini2017Uniform, §4.1 (target maps, pp. 25-27); no paper statement of its own.
For `5 ≤ n` with `n` even, the quarter representative `ulhsEnd q (Real.pi / n)` of the least
depth `Real.pi / n` is a grid angle `ulhsGrid n k`, `k < n`. Shared by the four
`AsyncManyLink*` files that each carried a copy (cleanup #6753).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `ucf_lac_grid_end` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For `5 ≤ n` with `n = 2 * (n / 2)`, every angle `q` has its quarter end at offset `Real.pi / n`, namely `ulhsEnd q (Real.pi / n)`, equal to some grid angle `ulhsGrid n k` with `k < n`. -/
theorem ucf_lac_grid_end {n : ℕ} (hn : 5 ≤ n) (heven : n = 2 * (n / 2)) (q : ℝ) :
    ∃ k < n, ulhsEnd q (Real.pi / n) = ulhsGrid n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast heven
  have hmul : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  have hh : ((n / 2 : ℕ) : ℝ) * (Real.pi / n) = Real.pi / 2 := by
    have h : (2 * ((n / 2 : ℕ) : ℝ)) * (Real.pi / n) = Real.pi :=
      (congrArg (fun t : ℝ => t * (Real.pi / n)) hm.symm).trans hmul
    rw [mul_assoc] at h
    linarith only [h]
  unfold ulhsEnd
  split_ifs
  · refine ⟨0, by omega, ?_⟩
    simp [ulhsGrid, ulhsStep]
  · refine ⟨n / 2 - 1, by omega, ?_⟩
    rw [ulhs_grid_mul, Nat.cast_sub (show 1 ≤ n / 2 by omega), Nat.cast_one]
    linarith only [hh]
  · exact ⟨n / 2, by omega, by rw [ulhs_grid_mul]; linarith only [hh]⟩
  · refine ⟨n - 1, by omega, ?_⟩
    rw [ulhs_grid_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    linarith only [hmul]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
