module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `leader-election-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **goal** of the family `leader-election-agents`: the agents elect
exactly one leader, for good from some round on; in a round the goal is
`StableFrom` of the leader flags (hub task 129) ([Kshemkalyani2024AgentLE]).
Declared deviation: the programs are told the degree bound D and the rows read
D, not Δ; start = delay and termination = return_ are not read.

It is the goal the assembler of the model already has. -/
def familyGoal : GraphAgentGoal := leaderElectionAgentsGoal

end MobilityMatters.Survey.LeaderElectionAgents.Models
