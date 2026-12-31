module

public import MobilityMatters.Survey.ExplorationLuminous.Proofs.GridLibrary
public import MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll

@[expose] public section

/-!
# The grid rows of `exploration-luminous` on every grid of at least four rows and three columns

`Proofs.gridLibraryModel` reads the grid rows on the grids of the machine check of
`Theorems/GridThreeRobotsTwoColoursRange.lean` (`4 ≤ m ≤ 10`, `3 ≤ n ≤ 10`).  Since 4 Nov 2026 the
three-robot, two-colour algorithm is proved on **every** grid with `4 ≤ m` and `3 ≤ n`, by a
phase argument, not a machine check (`Theorems/GridThreeRobotsTwoColoursAll.lean`).  This file
reads the same rows on all those grids (`gridAllModel`).

**Still a sub-family.**  The survey's results are for every `a × b` grid with `a ≥ 2`, `b ≥ 3`
([Nagahama2022Grid]).  The robots cannot tell the rows from the columns, so the grids covered here
are, up to transposition, all of them except the grids of width two and the `3 × 3` grid; and on
those the algorithm fails **from every start**: an exhaustive search over all starts of three
robots with two colours on the grids `2 × 3` to `2 × 6` and `3 × 3`, with the reference
implementation (`search/grid2/alg32.py`), finds none that explores and terminates.  So these
rows need another algorithm (the paper's own, with four or five robots) on the small grids, and
stay `PROVED (SUB-FAMILY)`.  The model has one algorithm (`Algo := Unit`), as `gridLibraryModel`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAll

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Proofs

/-- **The model of the library on every grid with `4 ≤ m`, `3 ≤ n`**, for the variant "Grids,
FSYNC, terminating, no chirality, `φ = 1`". -/
def gridAllModel : Model where
  assumptions := Claims.exploration_luminous.assumptions_grid_fsync_stop
  World := { mn : ℕ × ℕ // 4 ≤ mn.1 ∧ 3 ≤ mn.2 }
  Algo := Unit
  goal _ w := MobilityMatters.Theorems.GridThreeRobotsTwoColours.ThreeRobotsTwoColoursExplore
    w.1.1 w.1.2
  Solves _ w := MobilityMatters.Theorems.GridThreeRobotsTwoColours.ThreeRobotsTwoColoursExplore
    w.1.1 w.1.2
  team _ := 3
  size w := w.1.1 * w.1.2
  edges _ := 0
  degree _ := 4
  agents _ := 3
  colours _ := 2
  bits _ _ := 0
  time _ _ := 0

/-- The same model, with the assumptions of the chirality variant (the transfer from the
adversary without chirality is by inclusion, as for `gridLibraryModelChirality`). -/
def gridAllModelChirality : Model :=
  { gridAllModel with
    assumptions := Claims.exploration_luminous.assumptions_grid_fsync_stop_chirality }

/-- The same model, with the assumptions of the `φ = 2` variant (the transfer from `φ = 1` is by
inclusion of the views, as for `gridLibraryModelPhi2`). -/
def gridAllModelPhi2 : Model :=
  { gridAllModel with
    assumptions := Claims.exploration_luminous.assumptions_grid_fsync_stop_phi2 }

theorem explores (w : { mn : ℕ × ℕ // 4 ≤ mn.1 ∧ 3 ≤ mn.2 }) :
    MobilityMatters.Theorems.GridThreeRobotsTwoColours.ThreeRobotsTwoColoursExplore w.1.1 w.1.2 :=
  MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll.explores_and_terminates_all
    w.1.1 w.1.2 w.2.1 w.2.2

/-- [Nagahama2022Grid], `grid-fsync-stop` (at most four robots, three colours), on every grid with
`4 ≤ m`, `3 ≤ n`. -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_0 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_0 gridAllModel rfl :=
  ⟨(), fun _ => by simp [gridAllModelChirality, gridAllModelPhi2, gridAllModel], fun _ => by simp [gridAllModelChirality, gridAllModelPhi2, gridAllModel], trivial, trivial, ⟨⟨(4, 3), by norm_num, by norm_num⟩, trivial⟩,
    fun w _ => explores w⟩

/-- [Nagahama2022Grid], `grid-fsync-stop` (at most five robots, two colours). -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_1 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_1 gridAllModel rfl :=
  ⟨(), fun _ => by simp [gridAllModelChirality, gridAllModelPhi2, gridAllModel], fun _ => by simp [gridAllModelChirality, gridAllModelPhi2, gridAllModel], trivial, trivial, ⟨⟨(4, 3), by norm_num, by norm_num⟩, trivial⟩,
    fun w _ => explores w⟩

/-- [Nagahama2022Grid], `grid-fsync-stop-chirality` (three robots, two colours). -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1
      gridAllModelChirality rfl :=
  ⟨(), fun _ => by simp [gridAllModelChirality, gridAllModelPhi2, gridAllModel], fun _ => by simp [gridAllModelChirality, gridAllModelPhi2, gridAllModel], trivial, trivial, ⟨⟨(4, 3), by norm_num, by norm_num⟩, trivial⟩,
    fun w _ => explores w⟩

/-- [Nagahama2022Grid], `grid-fsync-stop-phi2` (three robots, two colours). -/
theorem obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0
      gridAllModelPhi2 rfl :=
  ⟨(), fun _ => by simp [gridAllModelChirality, gridAllModelPhi2, gridAllModel], fun _ => by simp [gridAllModelChirality, gridAllModelPhi2, gridAllModel], trivial, trivial, ⟨⟨(4, 3), by norm_num, by norm_num⟩, trivial⟩,
    fun w _ => explores w⟩

#print axioms obligation_Nagahama2022Grid_grid_fsync_stop_0
#print axioms obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0

end MobilityMatters.Survey.ExplorationLuminous.GridAll
