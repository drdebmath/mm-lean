module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.DynamicRing
public import MobilityMatters.Formalization.Claims.DynamicExploration
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.DynamicExploration.Models.Common
public import MobilityMatters.Survey.DynamicExploration.Models.Ring
public import MobilityMatters.Survey.DynamicExploration.Models.V1Interval
public import MobilityMatters.Survey.DynamicExploration.Models.Assumptions.Ring
public import MobilityMatters.Survey.DynamicExploration.Models.Assumptions.V1Interval

@[expose] public section


/-!
# The models of the variants of the family `dynamic-exploration`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.dynamic_exploration.assumptions_<variant>`).

The goal of the family is a team of agents explores the dynamic graph, and
stops or keeps exploring it ([DiLuna2020Dynamic]; [Gotoh2021Dynamic]). The
assembler of the model `MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/DynamicExploration/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `ring` | `model_ring` |
| `1-interval` | `model_v_1_interval` |
| `temporal` | **none**: the value `temporal` of the axis `dynamics` is not implemented: the graph-agent engine runs on the fixed graph of the instance; the temporal graph of the goal would be the constant one (defect queue item 38) |

The variants with **no** model, and why:

* `temporal`: the value `temporal` of the axis `dynamics` is not
implemented: the graph-agent engine runs on the fixed graph of the instance;
the temporal graph of the goal would be the constant one (defect queue item
38).

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.DynamicExploration.Models

end MobilityMatters.Survey.DynamicExploration.Models
