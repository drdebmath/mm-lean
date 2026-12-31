module

public import MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery
public import MobilityMatters.Assemble.LuminousGrid.GridFsyncStop

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Three robots with two colours: the survey's claim on `grid-fsync-stop`

Linkage (audit task 328): class (a), the row theorem itself: `result_grid_fsync_stop_two` states
`Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_1` over the generated
model `Assemble.LuminousGrid.assemble` (record `exploration-luminous/grid-fsync-stop/result/Nagahama2022Grid#d8f9298caa494c87e1273a20399530fccca1b79b68e0e38f0b3b2cb180e526ce`); it is restated by
`Survey/ExplorationLuminous/GeneratedGrid.lean` `result_grid_fsync_stop_two` over
`model_grid_fsync_stop`.  Reachable (root import).

Moved on 13 Nov 2026 from `GridThreeRobotsTwoColoursEvery.lean`, verbatim and in the same
namespace and section (the full name is unchanged): the one theorem of that file that reads the
generated claims, so that a change of a statement of the variant no longer rebuilds that file
and what imports it.
-/

namespace MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery

open MobilityMatters.Theorems.GridThreeRobotsTwoColours
open MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll
open MobilityMatters.Theorems.GridThreeRobotsStrips
open MobilityMatters.Theorems.GridThreeRobotsThreeColours
  (swapP trB trC run2_tr viewOf_tr explores_tr mem_visited2_iff)

section General
open MobilityMatters.Assemble.LuminousGrid
  (GCell lexLt GCell.lt nbLtG permG betterG leastOfG canonG GView GBot GConfig countG contentG
    nbhdG viewG GridAlgo stepG runG AdmissibleG visitedG SolvesGrid StartOnGrid assemble)

/-- **[Nagahama2022Grid], `grid-fsync-stop`: five robots with two colours suffice** (in fact
three robots with two colours do, `twoAlgo`). -/
theorem result_grid_fsync_stop_two :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_1
      MobilityMatters.Assemble.LuminousGrid.assemble rfl := by
  refine ⟨twoAlgo, fun _ => by show 3 ≤ 5; norm_num, fun _ => by show 2 ≤ 2; exact le_refl 2,
    trivial, trivial, ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, ?_⟩
  intro w _
  exact twoAlgo_solves w.1.1 w.1.2 w.2

end General

end MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery

#print axioms MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery.result_grid_fsync_stop_two
