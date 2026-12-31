module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.MstAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MstAgents.Models.Common
public import MobilityMatters.Survey.MstAgents.Models.Dispersed
public import MobilityMatters.Survey.MstAgents.Models.Arbitrary
public import MobilityMatters.Survey.MstAgents.Models.Assumptions.Dispersed
public import MobilityMatters.Survey.MstAgents.Models.Assumptions.Arbitrary

@[expose] public section


/-!
# The models of the variants of the family `mst-agents`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.mst_agents.assumptions_<variant>`).

The goal of the family is the agents build a minimum spanning tree of the
graph ([Chand2025Trees]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/MstAgents/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `dispersed` | `model_dispersed` |
| `arbitrary` | `model_arbitrary` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.MstAgents.Models

end MobilityMatters.Survey.MstAgents.Models
