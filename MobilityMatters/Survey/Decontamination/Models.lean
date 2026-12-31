module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.Decontamination
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Decontamination.Models.Common
public import MobilityMatters.Survey.Decontamination.Models.UnknownMonotone
public import MobilityMatters.Survey.Decontamination.Models.Assumptions.UnknownMonotone

@[expose] public section


/-!
# The models of the variants of the family `decontamination`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.decontamination.assumptions_<variant>`).

The goal of the family is a team of agents decontaminates the network, and the
clean part stays connected ([Barriere2002Capture]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/Decontamination/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `trees` | **none**: the value `known` of the axis `knowledge` is not implemented: the graph-agent engine does not give the graph to the agents (the value only drops a monotonicity clause that never fires) (defect queue item 38) |
| `hypercube` | **none**: the value `known` of the axis `knowledge` is not implemented: the graph-agent engine does not give the graph to the agents (the value only drops a monotonicity clause that never fires) (defect queue item 38) |
| `unknown-monotone` | `model_unknown_monotone` |
| `dynamic-monotone` | **none**: the assembler does not write down the axis `knowledge`; the assembler does not write down the axis `timing` |

The variants with **no** model, and why:

* `trees`: the value `known` of the axis `knowledge` is not implemented: the
graph-agent engine does not give the graph to the agents (the value only
drops a monotonicity clause that never fires) (defect queue item 38).
* `hypercube`: the value `known` of the axis `knowledge` is not implemented:
the graph-agent engine does not give the graph to the agents (the value only
drops a monotonicity clause that never fires) (defect queue item 38).
* `dynamic-monotone`: the assembler does not write down the axis
`knowledge`; the assembler does not write down the axis `timing`.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Decontamination.Models

end MobilityMatters.Survey.Decontamination.Models
