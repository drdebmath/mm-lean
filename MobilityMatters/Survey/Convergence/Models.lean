module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.Convergence
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Convergence.Models.Async
public import MobilityMatters.Survey.Convergence.Models.Assumptions.Async

@[expose] public section


/-!
# The models of the variants of the family `convergence`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.convergence.assumptions_<variant>`).

The goal of the family is the robots get arbitrarily close to one common limit
point ([Cohen2005Gravitational], §1.1). The assembler of the model
`MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/Convergence/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `async` | `model_async` |
| `limited-ssync` | **none**: follow-up task: limited visibility and the per-group goal `GoalLimitedSsync` (hub task 123 models the variant `async` only) |
| `limited-async` | **none**: follow-up task: k-ASYNC scheduler and connected start needed (hub task 189) |

The variants with **no** model, and why:

* `limited-ssync`: follow-up task: limited visibility and the per-group goal
`GoalLimitedSsync` (hub task 123 models the variant `async` only).
* `limited-async`: follow-up task: k-ASYNC scheduler and connected start
needed (hub task 189).

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Convergence.Models

end MobilityMatters.Survey.Convergence.Models
