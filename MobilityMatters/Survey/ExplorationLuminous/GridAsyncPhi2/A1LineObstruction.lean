module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Line.Interior
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Line.Finite
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Line.Grid

@[expose] public section

/-!
# A1 on lines: four oblivious one-colour robots do not explore a long line

Supplementary obstruction (hub task #630; coordinator ruling of 21 Nov 2026 on #606/#601/#442).
Bramas2026AsyncGrid §2 (printed p. 3, PDF p. 4) quantifies only over grids with at least `n` lines
and columns (engine finding GR4); this file shows that the generated model, which also admits the
`1 × b` and `b × 1` lines, makes the four-robot one-colour row false on long lines.

| Source | Lean name | Status |
| --- | --- | --- |
| GR4 instance condition (lines beyond Bramas2026AsyncGrid §2), #606 evidence | `a1LineObstruction` | PROVED (supplementary; not a survey row and not a theorem of the paper) |

The scheduler is the one of `Explores`: fair rounds in which an arbitrary nonempty set of robots
acts atomically. The rule may depend on `b`; the start is arbitrary and towers are allowed.

The bound: the proofs give `b0 = 2 * B + 409`, where `B` is the confinement bound of
`lineInteriorFour` (`409 = 2 * (3 + 3 * (65 + 2)) + 1`, with `65` the bound of `lff_solo`).
`B` is at least `400` and comes from the strategy certificate `l4Cert`; its numeral is not
evaluated, so the theorem states only that `b0` exists. No claim is made for shorter lines.

Route: `lineInteriorFour` (every rule and start has a fair run on the unbounded line that stays
within `B` nodes of the initial interval, also when robots with a symmetric view move),
`lineFiniteFour_of_interior` (on every long segment the adversary brings the four robots away from
the walls and then confines them, so a node is no longer visited), `a1LineGridRow` and
`a1LineGridColumn` (the line run as an execution of `egoSystem` on `1 × b` and on `b × 1`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- For every long enough line, in either orientation, no one-colour rule lets four oblivious
robots with visibility 2 explore perpetually from any start. -/
theorem a1LineObstruction :
    ∃ b0 : ℕ, ∀ b ≥ b0,
      (∀ (start : Fin 4 → Fin 1 × Fin b) (rule : Rule 1),
        ¬ Explores (fun _ => (0 : Fin 1)) 0 start rule) ∧
      (∀ (start : Fin 4 → Fin b × Fin 1) (rule : Rule 1),
        ¬ Explores (fun _ => (0 : Fin 1)) 0 start rule) := by
  obtain ⟨B, hB⟩ := lineInteriorFour
  obtain ⟨n0, -, hn⟩ := lineFiniteFour_of_interior B hB
  exact ⟨n0, fun b hb => ⟨fun start rule => a1LineGridRow (hn b hb) start rule,
    fun start rule => a1LineGridColumn (hn b hb) start rule⟩⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
