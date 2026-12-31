module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **goal** of the family `evacuation`: every robot of the team reaches
one of the exits ([Czyzowicz2014Evacuating]), scored by the **evacuation
time**.

It is the goal the assembler of the model already has. -/
def familyGoal : SearchGoal := evacuationGoal

end MobilityMatters.Survey.Evacuation.Models
