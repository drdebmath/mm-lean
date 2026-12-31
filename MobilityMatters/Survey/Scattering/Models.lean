module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.Scattering
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Scattering.Models.SsyncRandomized
public import MobilityMatters.Survey.Scattering.Models.WeakMultiplicity
public import MobilityMatters.Survey.Scattering.Models.Async
public import MobilityMatters.Survey.Scattering.Models.AsyncWeak
public import MobilityMatters.Survey.Scattering.Models.AsyncRigidBlind
public import MobilityMatters.Survey.Scattering.Models.Limited
public import MobilityMatters.Survey.Scattering.Models.Assumptions.SsyncRandomized
public import MobilityMatters.Survey.Scattering.Models.Assumptions.WeakMultiplicity
public import MobilityMatters.Survey.Scattering.Models.Assumptions.Async
public import MobilityMatters.Survey.Scattering.Models.Assumptions.AsyncWeak
public import MobilityMatters.Survey.Scattering.Models.Assumptions.AsyncRigidBlind
public import MobilityMatters.Survey.Scattering.Models.Assumptions.Limited

@[expose] public section


/-!
# The models of the variants of the family `scattering`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.scattering.assumptions_<variant>`).

The goal of the family is the robots, possibly starting on common points,
reach pairwise distinct points and stay there ([Dieudonne2009Scatter], §2).
The assembler of the model `MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/Scattering/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `ssync-randomized` | `model_ssync_randomized` |
| `weak-multiplicity` | `model_weak_multiplicity` |
| `async` | `model_async` |
| `async-weak` | `model_async_weak` |
| `async-rigid-blind` | `model_async_rigid_blind` |
| `limited` | `model_limited` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Scattering.Models

end MobilityMatters.Survey.Scattering.Models
