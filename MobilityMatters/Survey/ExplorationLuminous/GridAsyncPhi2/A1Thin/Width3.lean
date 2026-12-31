module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Thin.Width3Horizontal
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Thin.Width3Vertical

@[expose] public section

/-!
# Supplementary thin-grid case (GR4) of Bramas2026AsyncGrid §4.1: grids of width three.

| Source | Lean name | Status |
|---|---|---|
| Bramas2026AsyncGrid §4.1 (GR4 thin grids) | `a1ThinWidth3` | PROVED (hub task 608; the two orientations are tasks #627 and #628, both proved) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- Four oblivious one-colour robots perpetually explore the grids of this width. -/
theorem a1ThinWidth3 (a b : ℕ) (hsize : (a = 3 ∧ 3 ≤ b) ∨ (b = 3 ∧ 3 ≤ a)) :
    ∃ (start : Fin 4 → Fin a × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  rcases hsize with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
  · exact a1ThinWidth3Horizontal b hb
  · exact a1ThinWidth3Vertical a ha

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
