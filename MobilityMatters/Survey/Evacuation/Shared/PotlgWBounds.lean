module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Shared enclosure of `w = d / (1 + μ u v)` (potential step, Evacuation disk-priority)

Hub task 5123: deduplicates `potLg_w_bounds` (`DiskPriorityPotentialLeftBoundLarge`) and
`potMid_w_bounds` (`DiskPriorityPotentialLeftBoundMid`), whose statements and proofs were identical.
No survey claim.

| source | Lean name | status |
| --- | --- | --- |
| `wL ≤ d/(1+μuv) ≤ wU` from `wL(1+μu·uv) ≤ d ≤ wU(1+μl·uv)`, `μl ≤ μ ≤ μu` | `potlg_w_bounds` | PROVED |
-/

namespace MobilityMatters.Survey.Evacuation.Shared

/-- Enclosure of `w = d / (1 + μ u v)`. -/
lemma potlg_w_bounds (μ μl μu d u v wL wU : ℝ) (hμ1 : μl ≤ μ) (hμ2 : μ ≤ μu)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hμl : 0 ≤ μl) (hwL : 0 ≤ wL) (hwU : 0 ≤ wU)
    (n1 : wL * (1 + μu * u * v) ≤ d)
    (n2 : d ≤ wU * (1 + μl * u * v)) :
    wL ≤ d / (1 + μ * u * v) ∧ d / (1 + μ * u * v) ≤ wU := by
  have hX : 0 ≤ u * v := mul_nonneg hu hv
  have hden : 0 < 1 + μ * u * v := by
    have : 0 ≤ μ * u * v := by rw [mul_assoc]; exact mul_nonneg (hμl.trans hμ1) hX
    linarith
  constructor
  · rw [le_div_iff₀ hden]
    have : wL * (1 + μ * u * v) ≤ wL * (1 + μu * u * v) := by
      apply mul_le_mul_of_nonneg_left _ hwL
      have := mul_le_mul_of_nonneg_right hμ2 hX
      rw [mul_assoc, mul_assoc]; linarith
    exact this.trans n1
  · rw [div_le_iff₀ hden]
    have : wU * (1 + μl * u * v) ≤ wU * (1 + μ * u * v) := by
      apply mul_le_mul_of_nonneg_left _ hwU
      have := mul_le_mul_of_nonneg_right hμ1 hX
      rw [mul_assoc, mul_assoc]; linarith
    exact n2.trans this

end MobilityMatters.Survey.Evacuation.Shared
