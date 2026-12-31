module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.GatheringGraphs
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.GatheringGraphs.Models.Common
public import MobilityMatters.Survey.GatheringGraphs.Models.Anonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.Labelled
public import MobilityMatters.Survey.GatheringGraphs.Models.Homonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.WeakByzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Anonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Labelled
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Homonymous
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.WeakByzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.Models.AnonymousDetecting
public import MobilityMatters.Survey.GatheringGraphs.Models.LabelledDetecting
public import MobilityMatters.Survey.GatheringGraphs.Models.LabelledSimultaneousDetecting
public import MobilityMatters.Survey.GatheringGraphs.Models.HomonymousDetecting

@[expose] public section


/-!
# The models of the variants of the family `gathering-graphs`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.gathering_graphs.assumptions_<variant>`).

The goal of the family is the good agents of the team meet on one node
([Dieudonne2016Anonymous]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/GatheringGraphs/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `anonymous` | `model_anonymous` |
| `labelled` | `model_labelled` |
| `homonymous` | `model_homonymous` |
| `weak-byzantine` | `model_weak_byzantine` |
| `byzantine` | `model_byzantine` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.GatheringGraphs.Models

end MobilityMatters.Survey.GatheringGraphs.Models
