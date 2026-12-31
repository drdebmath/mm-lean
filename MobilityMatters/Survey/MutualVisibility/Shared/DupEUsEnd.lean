module

public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Mutual visibility: an interior-or-end point of a segment of reals

Shared helper of the fat-robot files `PivotsS1UpSight` (`us_end`), `PhaseCertS2NoEntPreWin`
(`w_us_end`) and `PhaseCertS2NoEntPreEnt` (`e_us_end`), which kept three identical copies
(hub task #6657).

| source | Lean name | status |
|---|---|---|
| (helper) a point of the segment between `a` and `b` that is not strictly inside it is an end | `dup_e_us_end` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

/-- A point of the segment between `a` and `b` that is not strictly inside it is an end. -/
theorem dup_e_us_end {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hb : ¬ (min a b < a + θ * (b - a) ∧ a + θ * (b - a) < max a b)) :
    a + θ * (b - a) = a ∨ a + θ * (b - a) = b := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hb
    have hx1 : a ≤ a + θ * (b - a) := by nlinarith
    have hx2 : a + θ * (b - a) ≤ b := by nlinarith
    rcases hx1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases hx2.eq_or_lt with h' | h'
    · exact Or.inr h'
    exact absurd ⟨h, h'⟩ hb
  · rw [min_eq_right hab, max_eq_left hab] at hb
    have hx1 : b ≤ a + θ * (b - a) := by nlinarith
    have hx2 : a + θ * (b - a) ≤ a := by nlinarith
    rcases hx1.eq_or_lt with h | h
    · exact Or.inr h.symm
    rcases hx2.eq_or_lt with h' | h'
    · exact Or.inl h'
    exact absurd ⟨h, h'⟩ hb

end MobilityMatters.Survey.MutualVisibility.Shared
