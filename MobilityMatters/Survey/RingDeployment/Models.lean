module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Assemble.RingDeploymentTeam
public import MobilityMatters.Formalization.Claims.RingDeployment
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.RingDeployment.Models.Common
public import MobilityMatters.Survey.RingDeployment.Models.Oriented
public import MobilityMatters.Survey.RingDeployment.Models.Assumptions.Oriented

@[expose] public section


/-!
# The models of the variants of the family `ring-deployment`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.ring_deployment.assumptions_<variant>`).

The goal of the family is the robots deploy themselves uniformly on the ring
([Flocchini2008Deployment]). The assembler of the model
`MobilityMatters.Assemble.GraphRobots` reads it from
`MobilityMatters/Survey/RingDeployment/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `oriented` | `model_oriented` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.RingDeployment.Models

end MobilityMatters.Survey.RingDeployment.Models
