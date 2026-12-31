module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Uniform.Narrow

@[expose] public section

/-!
# A1 as one rule for every grid with both sides at least four (hub task #1513, GR3)

| Source | Lean name | Status |
| --- | --- | --- |
| Bramas2026AsyncGrid §4.1, Theorem 4 (A1: 4 oblivious robots, 1 colour, `φ = 2`, common chirality) | `a1Uniform` | PROVED (one rule `A1U.withTowers A1U.rakeRule`: `A1U.a1Wide_withTowers` for both sides >= 5, `A1U.rake_explores` for a side four; subtasks #3119, #3120, #3121) |

Since hub task #1513 a program may not choose its rule by the grid sides (GR3). The per-grid
certificates `a1Wide` (hub task #600, both sides at least five, rule `A1W.a1Rule`) and
`a1ThinWidth4` (hub task #609, a side four, rule `w4Rule`) use two rules. This stub asks for one
rule that explores every grid with both sides at least four (the model's instance condition,
`GRID_EGO_FITS`), from a designated start that may depend on the grid. With `stitchUniform`
(`GridAsyncPhi2/Certificate.lean`) `Rows/GridAsyncPerpetualChiralityPhi2A1.lean` (hub task 7715) proves from it
the row `obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- **One rule of four one-colour robots explores every grid with both sides at least four.** -/
theorem a1Uniform :
    ∃ rule : Rule 1, ∀ a b : ℕ, 4 ≤ a → 4 ≤ b →
      ∃ start : Fin 4 → Fin a × Fin b, Explores (fun _ => 0) 0 start rule := by
  refine ⟨A1U.withTowers A1U.rakeRule, fun a b ha hb => ?_⟩
  by_cases h : 5 ≤ a ∧ 5 ≤ b
  · exact ⟨a1WStart a b h.1 h.2, A1U.a1Wide_withTowers _ a b h.1 h.2⟩
  · exact ⟨A1U.rakeStart a b ha hb, A1U.rake_explores a b ha hb (by omega)⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
