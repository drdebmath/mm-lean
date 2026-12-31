module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedSolves
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncStopChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncStopChirality

@[expose] public section

/-!
# The terminating grid row with chirality at `φ = 1`: two colours suffice for two robots

Over the generated model of `grid-fsync-stop-chirality` (`model_grid_fsync_stop_chirality`,
`Assemble/LuminousGridVariants.assembleChirality`: FSYNC, `φ = 1`, common chirality, towers
allowed, every grid `(2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)`), the algorithm `twoColFixed`
(`GridTwoColourFixed*.lean`: two robots, two colours, the 26-view table of
`proof/grid-two-colour-fixed-start.md`, and **one start for every grid**,
`SStar = ⟨(0,0), 0; (0,1), 1⟩`) explores every admitted grid and stops (`twoColFixed_solves`).

| obligation | theorem | status |
|---|---|---|
| `lb_Bramas2023Chirality_grid_fsync_stop_chirality_1` (2 robots need ≥ 3 colours) | `not_lb_colours_stop_chirality` | **NEGATION PROVED** |
| `optimal_colours_grid_fsync_stop_chirality` (three colours for two robots, tight) | `not_optimal_colours_stop_chirality` | **NEGATION PROVED** (its second conjunct is the obligation above) |
| two robots with two colours meet the goal on every admitted grid | `two_colours_stop_chirality` | proved (`Claim`) |

**The model's start policy.** The model lets a start depend on the size of the grid
(`GridAlgo.start : ∀ m n, …`).  The witness of the refutations does not use that freedom: its
start is the same configuration on every grid (`twoColFixed_start_const`), so the rows are
refuted also in the reading "one fixed corner formation" of [Nagahama2022Grid].
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedRows

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.GridPerpetualTwoColourTable (toC)
open MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixed (twoColFixed twoColFixed_solves
  SStar)

/-- `twoColFixed` explores every grid it admits, and stops. -/
theorem twoColFixed_admitted (w : model_grid_fsync_stop_chirality.World)
    (_hw : model_grid_fsync_stop_chirality.admits twoColFixed w) :
    model_grid_fsync_stop_chirality.Solves twoColFixed w :=
  twoColFixed_solves w.1.1 w.1.2 w.2

/-- The witness's start is the same configuration on every grid. -/
theorem twoColFixed_start_const (m n : ℕ) : twoColFixed.start m n = toC SStar := rfl

/-- **Two robots with two colours explore every admitted grid and stop** (FSYNC, `φ = 1`,
chirality). -/
theorem two_colours_stop_chirality :
    Claim model_grid_fsync_stop_chirality (Bound.exact 2) (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite :=
  ⟨twoColFixed, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, twoColFixed_admitted⟩

/-- **[Bramas2023Chirality] (via [Nagahama2022Grid]), "two robots need three colours" for
terminating exploration, in the generated model: FALSE.**  Two robots with two colours explore
every admitted grid and stop (`twoColFixed`, one start for every grid), so the obligation fails;
the class is inhabited (the `2 × 3` grid). -/
theorem not_lb_colours_stop_chirality :
    ¬ Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions := by
  intro h
  apply h
  exact ⟨twoColFixed, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial, trivial⟩,
    fun w hw _ => twoColFixed_admitted w hw⟩

/-- **The survey's "three colours for two robots, tight" is false in the generated model**: its
second conjunct is the obligation refuted above. -/
theorem not_optimal_colours_stop_chirality :
    ¬ Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_stop_chirality
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions :=
  fun h => not_lb_colours_stop_chirality h.2

end MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedRows

#print axioms MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedRows.two_colours_stop_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedRows.not_lb_colours_stop_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridTwoColourFixedRows.not_optimal_colours_stop_chirality
