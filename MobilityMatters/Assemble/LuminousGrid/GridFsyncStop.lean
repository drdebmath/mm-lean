module

public import MobilityMatters.Assemble.LuminousGrid
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStop

@[expose] public section

/-!
# The models of `LuminousGrid` for the variant `GridFsyncStop`

Moved on 13 Nov 2026 from `MobilityMatters/Assemble/LuminousGrid.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `LuminousGrid.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Assemble.LuminousGrid

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours
  (Dir syms nbrPos Move allNodes Config neighbourhood canon perm)
open MobilityMatters.Theorems.GridThreeRobotsStrips (run2 step2 stepAdv2 stepAdv2_eq_step2)
open MobilityMatters.Theorems.GridThreeRobotsThreeColours

/-- **The model of `grid-fsync-stop`**: the model of Nagahama, Ooshita and Inoue (IJNC 2022)
on every grid of the survey's range; the measures are the team and the number of colours. -/
def assemble : Model where
  assumptions := Claims.exploration_luminous.assumptions_grid_fsync_stop
  World := GridWorld
  Algo := GridAlgo
  goal alg w := SolvesGrid alg w.1.1 w.1.2
  Solves alg w := SolvesGrid alg w.1.1 w.1.2
  team _ := 0
  size w := w.1.1 * w.1.2
  edges w := w.1.1 * (w.1.2 - 1) + w.1.2 * (w.1.1 - 1)
  degree _ := 4
  agents alg := alg.robots
  colours alg := alg.colours
  bits _ _ := 0
  time _ _ := 0

theorem assemble_assumptions :
    assemble.assumptions = [("direction", "undirected"), ("dynamics", "static"),
      ("faults", "none"), ("goal", "terminating"), ("memory", "lights"), ("network", "grid"),
      ("scheduler", "fsync")] := rfl

/-- **[Nagahama2022Grid], `grid-fsync-stop`: four robots with three colours suffice** (in
fact three robots with three colours do, `threeAlgo`). -/
theorem result_grid_fsync_stop :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_0 assemble rfl := by
  refine ⟨threeAlgo, fun _ => by show 3 ≤ 4; norm_num, fun _ => le_refl 3, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, ?_⟩
  intro w _
  exact threeAlgo_solves w.1.1 w.1.2 w.2

end MobilityMatters.Assemble.LuminousGrid


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

#print axioms MobilityMatters.Assemble.LuminousGrid.result_grid_fsync_stop

