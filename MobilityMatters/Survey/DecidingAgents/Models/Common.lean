module

public import MobilityMatters.Assemble.DecidingAgents
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `deciding-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.DecidingAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents

/-- The **goal** of the family `deciding-agents`: every agent decides; on a
yes-instance all say yes, on a no-instance some agent says no, for every
assignment of identifiers ([Fraigniaud2017Decidability]).

It is the goal the assembler of the model already has. -/
def familyGoal : DecideGoal := decidingGoal

end MobilityMatters.Survey.DecidingAgents.Models
