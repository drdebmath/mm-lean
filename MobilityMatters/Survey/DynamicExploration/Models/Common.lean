module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `dynamic-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.DynamicExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **goal** of the family `dynamic-exploration`: a team of agents
explores the dynamic graph, and stops or keeps exploring it
([DiLuna2020Dynamic]; [Gotoh2021Dynamic]).

It is the goal the assembler of the model already has. -/
def familyGoal : GraphAgentGoal := dynamicExplorationGoal

end MobilityMatters.Survey.DynamicExploration.Models
