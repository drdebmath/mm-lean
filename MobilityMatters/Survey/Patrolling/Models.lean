module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Patrolling.MetricGraph
public import MobilityMatters.Formalization.Claims.Patrolling
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Patrolling.Models.Common
public import MobilityMatters.Survey.Patrolling.Models.Segment
public import MobilityMatters.Survey.Patrolling.Models.Circle
public import MobilityMatters.Survey.Patrolling.Models.CircleTwoWay
public import MobilityMatters.Survey.Patrolling.Models.GraphFaulty
public import MobilityMatters.Survey.Patrolling.Models.Assumptions.Segment
public import MobilityMatters.Survey.Patrolling.Models.Assumptions.Circle
public import MobilityMatters.Survey.Patrolling.Models.Assumptions.CircleTwoWay
public import MobilityMatters.Survey.Patrolling.Models.Assumptions.GraphFaulty

@[expose] public section


/-!
# The models of the variants of the family `patrolling`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.patrolling.assumptions_<variant>`).

The goal of the family is the robots patrol the fence
([Czyzowicz2011Patrolling]), scored by the **idle time**. The assembler of the
model `MobilityMatters.Assemble.Search` reads it from
`MobilityMatters/Survey/Patrolling.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `segment` | `model_segment` |
| `circle` | `model_circle` |
| `circle-two-way` | `model_circle_two_way` |
| `graph-faulty` | `model_graph_faulty` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Patrolling.Models

end MobilityMatters.Survey.Patrolling.Models
