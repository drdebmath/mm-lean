module

public import MobilityMatters.Assemble.BroadcastAgents
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `broadcast-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BroadcastAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents

/-- The **goal** of the family `broadcast-agents`: against every admissible
adversary (a connected spanning subgraph of the graph in every round, the
graph itself when it is static), some round has every agent holding the
message ([Das2026Broadcast], §2).

It is the goal the assembler of the model already has. -/
def familyGoal : BroadcastGoal := broadcastGoal

end MobilityMatters.Survey.BroadcastAgents.Models
