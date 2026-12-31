module

public import MobilityMatters.Assemble.LuminousGridVariants
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.GridFsyncStopChirality

@[expose] public section

/-!
# The models of `LuminousGridVariants` for the variant `GridFsyncStopChirality`

Moved on 13 Nov 2026 from `MobilityMatters/Assemble/LuminousGridVariants.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `LuminousGridVariants.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Assemble.LuminousGridVariants

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours
open MobilityMatters.Theorems.GridThreeRobotsTwoColoursAll (nbAt)
open MobilityMatters.Theorems.GridThreeRobotsTwoColoursEvery
open MobilityMatters.Assemble.LuminousGrid
  (GCell lexLt GCell.lt nbLtG permG betterG leastOfG canonG canonFrameG GView GBot GConfig
    countG contentG nbhdG GridAlgo GridWorld StartOnGrid)

/-- **The model of `grid-fsync-stop-chirality`.** -/
def assembleChirality : Model where
  assumptions := Claims.exploration_luminous.assumptions_grid_fsync_stop_chirality
  World := GridWorld
  Algo := GridAlgo
  goal alg w := SolvesC alg w.1.1 w.1.2
  Solves alg w := SolvesC alg w.1.1 w.1.2
  team _ := 0
  size w := w.1.1 * w.1.2
  edges w := w.1.1 * (w.1.2 - 1) + w.1.2 * (w.1.1 - 1)
  degree _ := 4
  agents alg := alg.robots
  colours alg := alg.colours
  bits _ _ := 0
  time _ _ := 0

/-- **[Nagahama2022Grid], `grid-fsync-stop-chirality`: three robots with two colours.** -/
theorem result_grid_fsync_stop_chirality :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_1
      assembleChirality rfl := by
  refine ⟨twoAlgoC, fun _ => by show 3 ≤ 3; exact le_refl 3,
    fun _ => by show 2 ≤ 2; exact le_refl 2, trivial, trivial, ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, ?_⟩
  intro w _
  exact twoAlgoC_solves w.1.1 w.1.2 w.2

end MobilityMatters.Assemble.LuminousGridVariants


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

#print axioms MobilityMatters.Assemble.LuminousGridVariants.result_grid_fsync_stop_chirality

