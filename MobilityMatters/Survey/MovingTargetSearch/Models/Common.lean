module

public import MobilityMatters.Assemble.MovingTarget
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `moving-target-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget

/-- The **goal** of the family `moving-target-search`: every robot stands on
the moving target ([Coleman2022Line]), scored by the **competitive ratio**.

It is the goal the assembler of the model already has. -/
def familyGoal : MTGoal := captureGoal

end MobilityMatters.Survey.MovingTargetSearch.Models
