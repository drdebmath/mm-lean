module

public import MobilityMatters.Survey.ExplorationLuminous.Rows.GridAsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Uniform
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Wide
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Thin.Width4
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.GridAsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# Perpetual grid exploration by four oblivious robots, one rule for every grid

| Source | Lean name | Status |
| --- | --- | --- |
| Bramas2026AsyncGrid, Table 1 and §4.1, Theorem 4 | `obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1` | PROVED over the generated model by our own rule `A1U.withTowers A1U.rakeRule` of `GridAsyncPhi2.a1Uniform` (hub task 3117), not the printed algorithm: one rule for every grid with both sides at least four; only the designated start reads the sides (GR3, hub task 1513). The older per-grid certificates are kept as `obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1_perGrid`. |

The instance condition from §2 (printed p. 3) requires both sides to be at least
the team size. In the per-grid result, for sides at least five the certificate is A1 from the authors'
simulator (hub task #600), rule `A1W.a1Rule`. When a side is four, the certificate is the
two-perimeter program from hub task #609 (rule `w4Rule`), which uses the model's
permission for towers. The certificates establish perpetual exploration under fair atomic
rounds (GR-async).

Since hub task #1513 (engine finding GR3 fixed) a program's compute does not read the sides.
`stitchUniform` (`GridAsyncPhi2/Certificate.lean`) turns the one rule of `a1Uniform` into a
program of the model, which proves the row. On the grids with a side four this rule also uses
towers, which the source does not.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChiralityPhi2

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

private theorem a1Certificate (a b : ℕ) (h : 4 ≤ a ∧ 4 ≤ b) :
    ∃ (start : Fin 4 → Fin a × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  by_cases hwide : 5 ≤ a ∧ 5 ≤ b
  · exact a1Wide a b (by omega) (by omega) hwide
  · exact a1ThinWidth4 a b (by omega)

/-- **Per-grid form of Bramas2026AsyncGrid Theorem 4** (not the row; GR3, hub task #1513): on
every grid with both sides at least four there are a designated start and a one-colour rule of four
robots that explores perpetually under every fair atomic scheduler and every choice of rotational
frames.  The rule depends on the grid (`w4Rule` when a side is four, `A1W.a1Rule` otherwise). -/
theorem obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1_perGrid
    (a b : ℕ) (h : 4 ≤ a ∧ 4 ≤ b) :
    ∃ (start : Fin 4 → Fin a × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule :=
  a1Certificate a b h

/-- **Bramas2026AsyncGrid Theorem 4**, the generated row: four robots, one colour, by our own
uniform rule. -/
theorem obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1 :
    Claims.exploration_luminous.obligation_Bramas2026AsyncGrid_grid_async_perpetual_chirality_phi2_1_at_model := by
  obtain ⟨rule, cert⟩ := a1Uniform
  obtain ⟨alg, hk, hc, solves⟩ := stitchUniform (fun _ => 0) 0 rule cert
  refine ⟨alg, fun _ => hk.le, fun _ => hc.le, trivial, trivial,
    ⟨⟨4, 4, by decide, by decide, fun _ _ => (0, 0)⟩, ⟨hk.le, hk.le⟩, trivial⟩, fun w hw => ?_⟩
  have h : alg.1.team ≤ w.a ∧ alg.1.team ≤ w.b := hw.1
  exact solves w (hk ▸ h.1) (hk ▸ h.2)

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncPerpetualChiralityPhi2
