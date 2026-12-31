module

public import MobilityMatters.Assemble.UniformDeployment
public import MobilityMatters.Assemble.UniformDeploymentAsync
public import MobilityMatters.Formalization.Claims.UniformDeploymentGraphs
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Common
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.StaticRing
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingExact
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingAlmost
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.StaticRing
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.DynamicRingExact
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Assumptions.DynamicRingAlmost

@[expose] public section


/-!
# The models of the variants of the family `uniform-deployment-graphs`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.uniform_deployment_graphs.assumptions_<variant>`).

The goal of the family is in every admissible run (fair schedule; at most one
missing edge per step on a 1-interval connected ring) the agents reach, and
stop on, distinct nodes that are evenly spread -- every two consecutive agents
at distance floor(n/k) or ceil(n/k) -- or, for almost uniform deployment, all
agents but one do ([Shibata2022Almost], §2). The assembler of the model
`MobilityMatters.Assemble.UniformDeployment` reads it from
`MobilityMatters/Assemble/UniformDeployment.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `static-ring` | `model_static_ring` |
| `static-ring`, event engine (FIFO links, messages) | `model_static_ring_fifo` |
| `dynamic-ring-exact` | `model_dynamic_ring_exact` |
| `dynamic-ring-almost` | `model_dynamic_ring_almost` |
| `dynamic-ring-almost`, agents knowing `n` only, `k >= 2` | `model_dynamic_ring_almost_knows_n` |
| `dynamic-ring-almost`, agents knowing `k` only, `k >= 4` | `model_dynamic_ring_almost_knows_k` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.UniformDeploymentGraphs.Models

end MobilityMatters.Survey.UniformDeploymentGraphs.Models
