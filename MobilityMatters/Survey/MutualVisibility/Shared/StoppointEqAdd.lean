module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# Mutual visibility: a non-rigid stop lies on the path

Shared helper of the `FstaSsync` and `LightsAsyncTime/Sharma2015Optimal` program files.

| source | Lean name | status |
|---|---|---|
| engine: non-rigid stop `stopPoint` is `p + θ (D - p)`, `0 < θ ≤ 1` | `stopPoint_eq_add_of_pos` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters.Plane

/-- A non-rigid stop is `p + θ (D - p)` with `0 < θ ≤ 1` (`δ > 0`). -/
theorem stopPoint_eq_add_of_pos (p D : P) (τ δ : ℝ) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ stopPoint p D τ δ = p + θ • (D - p) := by
  simp only [stopPoint]
  split_ifs with h1 h2 h3
  · exact ⟨1, one_pos, le_rfl, by rw [one_smul, add_sub_cancel]⟩
  · have hτ : 0 < τ := by
      by_contra hneg
      have h0 : τ = 0 := le_antisymm (not_lt.1 hneg) h2.1
      have hd := h2.2
      rw [h0, zero_mul] at hd
      linarith
    exact ⟨τ, hτ, (not_le.1 h1).le, rfl⟩
  · have hD : 0 < dist p D := lt_of_lt_of_le h3.1 h3.2
    exact ⟨δ / dist p D, div_pos hδ hD, (div_le_one hD).2 h3.2, rfl⟩
  · exact ⟨1, one_pos, le_rfl, by rw [one_smul, add_sub_cancel]⟩

end MobilityMatters.Survey.MutualVisibility.Shared
