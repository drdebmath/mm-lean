module

public import MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery
public import MobilityMatters.Theorems.GridThreeRobotsTwoColoursEveryClaim
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncStopChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncStopPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncStopChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridFsyncStopPhi2

@[expose] public section

/-!
# The grid row of `exploration-luminous`, over the generated model

Since 4 Nov 2026 the generated model of `grid-fsync-stop` is the general grid model of
[Nagahama2022Grid] (`Assemble/LuminousGrid.lean`): every team, every number of colours, every rule
table on the canonical `φ = 1` views (the multiset of colours on each node, walls), no chirality,
FSYNC, a designated start, on every grid of the survey's range (`a ≥ 2, b ≥ 3`, both orientations).

| obligation | theorem |
|---|---|
| `Nagahama2022Grid_grid_fsync_stop_0`: at most 4 robots, at most 3 colours | `result_grid_fsync_stop` |
| `Nagahama2022Grid_grid_fsync_stop_1`: at most 5 robots, at most 2 colours | `result_grid_fsync_stop_two` |
| `Nagahama2022Grid_grid_fsync_stop_chirality_1`: at most 3 robots, 2 colours (chirality) | `result_chirality` |
| `Nagahama2022Grid_grid_fsync_stop_phi2_0`: at most 3 robots, 2 colours (`φ = 2`) | `result_phi2` |

The witness has **three** robots and three colours (`Theorems/GridThreeRobotsThreeColours.lean`), one
robot fewer than the paper's algorithm.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedGrid

open MobilityMatters.Survey.ExplorationLuminous.Models

/-- **[Nagahama2022Grid], `grid-fsync-stop`: at most four robots and three colours explore every
grid of the range and terminate — PROVED over the generated model** (three robots suffice). -/
theorem result_grid_fsync_stop :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_0
      model_grid_fsync_stop model_grid_fsync_stop_assumptions :=
  MobilityMatters.Assemble.LuminousGrid.result_grid_fsync_stop

/-- **[Nagahama2022Grid], `grid-fsync-stop`: at most five robots and two colours explore every grid
of the range and terminate — PROVED over the generated model**: three robots with two colours suffice
on every grid (`Theorems/GridThreeRobotsTwoColoursEvery.lean`). -/
theorem result_grid_fsync_stop_two :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_1
      model_grid_fsync_stop model_grid_fsync_stop_assumptions :=
  MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery.result_grid_fsync_stop_two

/-- **`grid-fsync-stop-chirality`: three robots, two colours — PROVED over the generated model**
(the chirality model of `Assemble/LuminousGridVariants.lean`: the adversary's frames are rotations;
the two-colour algorithm's runs there are runs of the model without chirality). -/
theorem result_chirality :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions :=
  MobilityMatters.Assemble.LuminousGridVariants.result_grid_fsync_stop_chirality

/-- **`grid-fsync-stop-phi2`: three robots, two colours — PROVED over the generated model** (the
`φ = 2` model: the 12 nodes within distance two; the algorithm reads the distance-one part). -/
theorem result_phi2 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_phi2_0
      model_grid_fsync_stop_phi2 model_grid_fsync_stop_phi2_assumptions :=
  MobilityMatters.Assemble.LuminousGridVariants.result_grid_fsync_stop_phi2

#print axioms result_chirality
#print axioms result_phi2
#print axioms result_grid_fsync_stop
#print axioms result_grid_fsync_stop_two

end MobilityMatters.Survey.ExplorationLuminous.GeneratedGrid
