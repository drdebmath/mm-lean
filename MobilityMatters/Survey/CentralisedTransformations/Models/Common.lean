module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `centralised-transformations`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **goal** of the family `centralised-transformations`: the modules are
transformed into the target shape ([Michail2019Transformation]), scored by the
number of **moves**.

It is the goal the assembler of the model already has. -/
def familyGoal : MatterGoal := centralisedGoal

end MobilityMatters.Survey.CentralisedTransformations.Models
