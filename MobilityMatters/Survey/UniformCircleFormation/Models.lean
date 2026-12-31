module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.UniformCircleFormation
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.UniformCircleFormation.Models.Async
public import MobilityMatters.Survey.UniformCircleFormation.Models.Ssync
public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLights
public import MobilityMatters.Survey.UniformCircleFormation.Models.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.FatSsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.FatAsyncLimited
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.Async
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.Ssync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.OpaqueLights
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.OpaqueLightsFsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.FatSsync
public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.FatAsyncLimited

@[expose] public section


/-!
# The models of the variants of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.uniform_circle_formation.assumptions_<variant>`).

The goal of the family is the robots, starting on distinct points, reach the
vertices of a regular n-gon, one robot on each vertex, and stay there
([Flocchini2017Uniform], §2). The assembler of the model
`MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/UniformCircleFormation/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `async` | `model_async` |
| `ssync` | `model_ssync` |
| `opaque-lights` | `model_opaque_lights` |
| `opaque-lights-fsync` | `model_opaque_lights_fsync` |
| `fat-ssync` | `model_fat_ssync` |
| `fat-async-limited` | `model_fat_async_limited` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.UniformCircleFormation.Models

end MobilityMatters.Survey.UniformCircleFormation.Models
