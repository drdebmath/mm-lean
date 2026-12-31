module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.SubgraphCountingAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.SubgraphCountingAgents.Models.Common
public import MobilityMatters.Survey.SubgraphCountingAgents.Models.Triangles
public import MobilityMatters.Survey.SubgraphCountingAgents.Models.Butterflies
public import MobilityMatters.Survey.SubgraphCountingAgents.Models.Assumptions.Triangles
public import MobilityMatters.Survey.SubgraphCountingAgents.Models.Assumptions.Butterflies

@[expose] public section


/-!
# The models of the variants of the family `subgraph-counting-agents`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.subgraph_counting_agents.assumptions_<variant>`).

The goal of the family is every node reports the number of triangles (or
butterflies) through it ([Chand2026Triangle]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/SubgraphCountingAgents/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `triangles` | `model_triangles` |
| `butterflies` | `model_butterflies` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.SubgraphCountingAgents.Models

end MobilityMatters.Survey.SubgraphCountingAgents.Models
