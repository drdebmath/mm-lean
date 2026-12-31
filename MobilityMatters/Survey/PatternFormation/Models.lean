module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.PatternFormation
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.PatternFormation.Models.AsyncDisoriented
public import MobilityMatters.Survey.PatternFormation.Models.Chirality
public import MobilityMatters.Survey.PatternFormation.Models.OneAxis
public import MobilityMatters.Survey.PatternFormation.Models.Compass
public import MobilityMatters.Survey.PatternFormation.Models.Randomized
public import MobilityMatters.Survey.PatternFormation.Models.RandomizedChirality
public import MobilityMatters.Survey.PatternFormation.Models.OpaqueLights
public import MobilityMatters.Survey.PatternFormation.Models.Limited
public import MobilityMatters.Survey.PatternFormation.Models.OpaqueLightsCompass
public import MobilityMatters.Survey.PatternFormation.Models.OpaqueObliviousCompass
public import MobilityMatters.Survey.PatternFormation.Models.FatLights
public import MobilityMatters.Survey.PatternFormation.Models.FatRandomizedFsync
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.AsyncDisoriented
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.Chirality
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OneAxis
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.Compass
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.Randomized
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.RandomizedChirality
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueLights
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.Limited
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueLightsCompass
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueObliviousCompass
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.FatLights
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.FatRandomizedFsync

@[expose] public section


/-!
# The models of the variants of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.pattern_formation.assumptions_<variant>`).

The goal of the family is the robots form the pattern of the instance and keep
it ([Suzuki1999Formation], §2). The assembler of the model
`MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/PatternFormation/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `async-disoriented` | `model_async_disoriented` |
| `chirality` | `model_chirality` |
| `one-axis` | `model_one_axis` |
| `compass` | `model_compass` |
| `randomized` | `model_randomized` |
| `randomized-chirality` | `model_randomized_chirality` |
| `opaque-lights` | `model_opaque_lights` |
| `limited` | `model_limited` |
| `opaque-lights-compass` | `model_opaque_lights_compass` |
| `opaque-oblivious-compass` | `model_opaque_oblivious_compass` |
| `fat-lights` | `model_fat_lights` |
| `fat-randomized-fsync` | `model_fat_randomized_fsync` |

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.PatternFormation.Models

end MobilityMatters.Survey.PatternFormation.Models
