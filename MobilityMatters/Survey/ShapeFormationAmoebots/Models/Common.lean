module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `shape-formation-amoebots`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **goal** of the family `shape-formation-amoebots`: the particles form
the target shape ([DiLuna2020Shape]), scored by the number of **rounds**.

It is the goal the assembler of the model already has. -/
def familyGoal : MatterGoal := shapeFormationGoal

end MobilityMatters.Survey.ShapeFormationAmoebots.Models
