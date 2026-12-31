module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.MisAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MisAgents.Models.Common
public import MobilityMatters.Survey.MisAgents.Models.NoKnowledge
public import MobilityMatters.Survey.MisAgents.Models.Rooted
public import MobilityMatters.Survey.MisAgents.Models.Assumptions.NoKnowledge
public import MobilityMatters.Survey.MisAgents.Models.Assumptions.Rooted

@[expose] public section


/-!
# The models of the variants of the family `mis-agents`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.mis_agents.assumptions_<variant>`).

The goal of the family is the agents settle on the nodes of a maximal
independent set ([Kshemkalyani2024AgentLE]). The assembler of the model
`MobilityMatters.Assemble.GraphAgents` reads it from
`MobilityMatters/Survey/MisAgents/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `known-n-delta` | **none**: the value `n-delta` of the axis `knowledge` is not implemented: the graph-agent engine does not give `n` and `Δ` to the program (the value would be read as `none`) (defect queue item 38) |
| `no-knowledge` | `model_no_knowledge` |
| `rooted` | `model_rooted` |

The variants with **no** model, and why:

* `known-n-delta`: the value `n-delta` of the axis `knowledge` is not
implemented: the graph-agent engine does not give `n` and `Δ` to the program
(the value would be read as `none` ) (defect queue item 38).

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.MisAgents.Models

end MobilityMatters.Survey.MisAgents.Models
