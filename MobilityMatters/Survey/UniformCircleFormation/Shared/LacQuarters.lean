module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Shared `lac_quarters` for the Uniform Circle Formation `lac*` development

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2017Uniform] §4.1 (target map on the half-step grid), helper | `ucf_lac_quarters` | PROVED |

The proof of `lac_quarters` was copied in eight files, each over its own private copies of
`lacDepth` and `lacEnd`. Here it is proved once, abstracting over the two functions through
their defining equations; each file specialises it with `fun _ => rfl`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- Every angle `q` lies in one of four quarters: it is `D q`, `π - D q`, `π + D q` or
`2π - D q`, and the end point `E q d` is the matching point at depth `d`. -/
theorem ucf_lac_quarters (D : ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (hD : ∀ q, D q = if q ≤ Real.pi / 2 then q
      else if q ≤ Real.pi then Real.pi - q
      else if q ≤ 3 * Real.pi / 2 then q - Real.pi
      else 2 * Real.pi - q)
    (hE : ∀ q d, E q d = if q ≤ Real.pi / 2 then d
      else if q ≤ Real.pi then Real.pi - d
      else if q ≤ 3 * Real.pi / 2 then Real.pi + d
      else 2 * Real.pi - d)
    (q d : ℝ) :
    (q = D q ∧ E q d = d) ∨
    (q = Real.pi - D q ∧ E q d = Real.pi - d) ∨
    (q = Real.pi + D q ∧ E q d = Real.pi + d) ∨
    (q = 2 * Real.pi - D q ∧ E q d = 2 * Real.pi - d) := by
  rw [hD q, hE q d]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨by ring, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by ring, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by ring, rfl⟩))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
