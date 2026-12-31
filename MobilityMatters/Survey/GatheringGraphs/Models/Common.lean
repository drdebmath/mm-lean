module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `gathering-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **goal** of the family `gathering-graphs`: the good agents of the team
meet on one node ([Dieudonne2016Anonymous]).

It is the goal the assembler of the model already has. -/
def familyGoal : GraphAgentGoal := gatheringGraphsGoal

end MobilityMatters.Survey.GatheringGraphs.Models
