module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.LeaderElectionAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAgents.Models.Common
public import MobilityMatters.Survey.LeaderElectionAgents.Models.NoKnowledge
public import MobilityMatters.Survey.LeaderElectionAgents.Models.Assumptions.NoKnowledge

@[expose] public section


/-!
# The models of the variants of the family `leader-election-agents`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.leader_election_agents.assumptions_<variant>`).

The goal of the family is the agents elect exactly one leader, for good from
some round on; in a round the goal is `StableFrom` of the leader flags (hub
task 129) ([Kshemkalyani2024AgentLE]). Declared deviation: the programs are
told the degree bound D and the rows read D, not Δ; start = delay and
termination = return_ are not read. The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/LeaderElectionAgents/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `no-knowledge` | `model_no_knowledge` |
| `known-n-delta` | **none**: the value `n-delta` of the axis `knowledge` is not implemented: the graph-agent engine does not give `n` and `Δ` to the program (the value would be read as `none`) (defect queue item 38) |

The variants with **no** model, and why:

* `known-n-delta`: the value `n-delta` of the axis `knowledge` is not
implemented: the graph-agent engine does not give `n` and `Δ` to the program
(the value would be read as `none` ) (defect queue item 38).

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.LeaderElectionAgents.Models

end MobilityMatters.Survey.LeaderElectionAgents.Models
