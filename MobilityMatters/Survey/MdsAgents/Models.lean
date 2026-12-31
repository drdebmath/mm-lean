module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.MdsAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MdsAgents.Models.Common
public import MobilityMatters.Survey.MdsAgents.Models.NoKnowledge
public import MobilityMatters.Survey.MdsAgents.Models.Assumptions.NoKnowledge

@[expose] public section


/-!
# The models of the variants of the family `mds-agents`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.mds_agents.assumptions_<variant>`).

The goal of the family is the agents mark a minimal dominating set of the
graph ([Chand2023Cover]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/MdsAgents/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `no-knowledge` | `model_no_knowledge` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.MdsAgents.Models

end MobilityMatters.Survey.MdsAgents.Models
