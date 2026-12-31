module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3.A3Train
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3.A3Three
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3.A3Transpose

@[expose] public section

/-!
# Bramas2026AsyncGrid §4.3, Theorem 6 (A3) without chirality, grids with both sides at least three

Subtask of hub task 766 (exploration-luminous / grid_async_perpetual_phi3). A per-grid
certificate: three robots with ONE colour (oblivious), visibility `φ = 3`, every one of the
eight frames of the square chosen per robot and per round (chirality none), every fair atomic
(SSYNC) scheduler, from a designated start: every node is occupied infinitely often.

| source | Lean | status |
|---|---|---|
| Thm 6 (A3: 3 oblivious robots, `φ = 3`, no chirality), grids with both sides ≥ 3, per-grid certificate | `a3FreeWide` | PROVED (from the three proved pieces below) |
| the train (paper's leader/followers snake, Fig. 20; paper's change of row, Fig. 22; own first-row turn and corner reversal), rows of length ≥ 4 | `a3Train` (task 1852) | PROVED |
| the `3 × 3` grid (own 16-step tour) | `a3Three` (task 1853) | PROVED |
| grids `3 × b`, `b ≥ 4`: the train along the long side, by transposition | `a3Transpose` (task 1854) | PROVED |
| the paper's own rule figures (Figs. 20–24) | — | NOT FORMALISED (not machine-readable; the witness is our own sequential rule in the paper's spirit, see task 1852) |

**Case split.** If `4 ≤ a` the train runs along the rows (`a3Train`); if `a = 3` and `4 ≤ b`
it runs along the columns, through the transposition of the grid (`a3Transpose`, the same
rule with the frames composed with `(x, y) ↦ (y, x)`, which the adversary may choose since
chirality is none); the `3 × 3` grid has its own tour (`a3Three`). The rule may depend on the
grid (GR3). Model notes (engine findings of task 240, cited): `async` is fair SSYNC (GR-async);
towers never occur in the tours.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-- An oblivious rule (one colour) on the egocentric grid. -/
abbrev Rule1 :=
  HopView (ℤ × ℤ) (Fin 1) → Fin 1 × RobotAct (ℤ × ℤ)

/-- **A3, per-grid certificate**: on every `a × b` grid with `3 ≤ a` and `3 ≤ b`, some start
and some oblivious rule make three robots with visibility three explore perpetually under every
fair run and every choice of frames. -/
theorem a3FreeWide (a b : ℕ) (hsize : 3 ≤ a ∧ 3 ≤ b) :
    ∃ (start : Fin 3 → Fin a × Fin b) (rule : Rule1),
      ∀ e : Execution (egoSystem a b 3 (Fin 1) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (0 : Fin 1)), 0)) →
        e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v := by
  by_cases ha : 4 ≤ a
  · exact a3Train a b ha hsize.2
  · by_cases hb : 4 ≤ b
    · obtain ⟨start, rule, h⟩ := a3Train b a hb hsize.1
      exact ⟨fun i => (start i).swap, rule, a3Transpose a b rule start h⟩
    · obtain rfl : a = 3 := by omega
      obtain rfl : b = 3 := by omega
      exact a3Three

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3
