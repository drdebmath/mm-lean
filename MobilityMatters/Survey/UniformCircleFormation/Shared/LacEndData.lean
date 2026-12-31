module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Shared `lac_end_data` for the Uniform Circle Formation `lac*` development

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2017Uniform] §4.1 (target map on the half-step grid), helper | `ucf_lac_end_data` | PROVED |

The proof of `lac_end_data` was copied in eight files, each over its own private copies of
`lacDepth`, `lacEnd` and `lacEndRank`. Here it is proved once, abstracting over the three
functions through their defining equations; each file specialises it with `fun _ => rfl`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- The end point of a quarter keeps its depth `d` and the end rank of the quarter. -/
theorem ucf_lac_end_data (D : ℝ → ℝ) (E : ℝ → ℝ → ℝ) (R : ℕ → ℝ → ℕ)
    (hD : ∀ q, D q = if q ≤ Real.pi / 2 then q
      else if q ≤ Real.pi then Real.pi - q
      else if q ≤ 3 * Real.pi / 2 then q - Real.pi
      else 2 * Real.pi - q)
    (hE : ∀ q d, E q d = if q ≤ Real.pi / 2 then d
      else if q ≤ Real.pi then Real.pi - d
      else if q ≤ 3 * Real.pi / 2 then Real.pi + d
      else 2 * Real.pi - d)
    (hR : ∀ n q, R n q = if q ≤ Real.pi / 2 then 0
      else if q ≤ Real.pi then n / 2 - 1
      else if q ≤ 3 * Real.pi / 2 then n / 2
      else n - 1)
    (n : ℕ) (q : ℝ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < Real.pi / 2) :
    D (E q d) = d ∧ R n (E q d) = R n q := by
  have hp := Real.pi_pos
  by_cases h0 : q ≤ Real.pi / 2
  · simp [hE, hD, hR, h0, hd1.le]
  · by_cases h1 : q ≤ Real.pi
    · simp [hE, hD, hR, h0, h1,
        show ¬ Real.pi - d ≤ Real.pi / 2 by linarith,
        show Real.pi - d ≤ Real.pi by linarith]
    · by_cases h2 : q ≤ 3 * Real.pi / 2
      · simp [hE, hD, hR, h0, h1, h2,
          show ¬ Real.pi + d ≤ Real.pi / 2 by linarith,
          show ¬ Real.pi + d ≤ Real.pi by linarith,
          show Real.pi + d ≤ 3 * Real.pi / 2 by linarith]
      · simp [hE, hD, hR, h0, h1, h2,
          show ¬ 2 * Real.pi - d ≤ Real.pi / 2 by linarith,
          show ¬ 2 * Real.pi - d ≤ Real.pi by linarith,
          show ¬ 2 * Real.pi - d ≤ 3 * Real.pi / 2 by linarith]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
