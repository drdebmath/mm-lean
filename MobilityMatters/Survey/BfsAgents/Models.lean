module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.BfsAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BfsAgents.Models.Common
public import MobilityMatters.Survey.BfsAgents.Models.Dispersed
public import MobilityMatters.Survey.BfsAgents.Models.Assumptions.Dispersed

@[expose] public section


/-!
# The models of the variants of the family `bfs-agents`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.bfs_agents.assumptions_<variant>`).

The goal of the family is the agents build a BFS tree of the graph, from a
root they choose ([Chand2025Trees]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/BfsAgents/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `dispersed` | `model_dispersed` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.BfsAgents.Models

end MobilityMatters.Survey.BfsAgents.Models
