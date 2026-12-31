module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Shared fact: the half-step grid `π/n + 2kπ/n` equals `(2k+1)(π/n)`

Source: elementary arithmetic. The statement `lac_grid_mul` was proved identically in eight files of
`Survey/UniformCircleFormation`, each for its own private `lacGrid`; this lemma abstracts over the
grid value (cleanup task #4919).

| Source | Lean name | Status |
| --- | --- | --- |
| elementary | `ucf_lac_grid_mul` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- If `G = π/n + 2kπ/n` then `G = (2k+1)(π/n)`. -/
theorem ucf_lac_grid_mul (n k : ℕ) {G : ℝ}
    (h : G = Real.pi / n + 2 * (k : ℝ) * Real.pi / n) :
    G = (2 * (k : ℝ) + 1) * (Real.pi / n) := by
  rw [h]
  ring

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
