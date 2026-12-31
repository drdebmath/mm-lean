module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.MutualVisibility
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MutualVisibility.Models.Lights
public import MobilityMatters.Survey.MutualVisibility.Models.LightsSsyncNonrigid
public import MobilityMatters.Survey.MutualVisibility.Models.FstaSsync
public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncOneAxis
public import MobilityMatters.Survey.MutualVisibility.Models.LightsFsyncChirality
public import MobilityMatters.Survey.MutualVisibility.Models.Fat
public import MobilityMatters.Survey.MutualVisibility.Models.FatFsync
public import MobilityMatters.Survey.MutualVisibility.Models.Crash
public import MobilityMatters.Survey.MutualVisibility.Models.Byzantine
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Lights
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsSsyncNonrigid
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.FstaSsync
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsAsyncOneAxis
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsFsyncChirality
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Fat
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.FatFsync
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Crash
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Byzantine

@[expose] public section


/-!
# The models of the variants of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.mutual_visibility.assumptions_<variant>`).

The goal of the family is the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7). The assembler of the model
`MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/MutualVisibility/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `lights` | `model_lights` |
| `lights-ssync-nonrigid` | `model_lights_ssync_nonrigid` |
| `fsta-ssync` | `model_fsta_ssync` |
| `lights-async-time` | `model_lights_async_time` |
| `lights-async-one-axis` | `model_lights_async_one_axis` |
| `lights-fsync-chirality` | `model_lights_fsync_chirality` |
| `fat` | `model_fat` |
| `fat-fsync` | `model_fat_fsync` |
| `crash` | `model_crash` |
| `crash-one-axis` | **none**: owed per-variant 2b through `Compose.composeMobilityT` (hub task 350): the plain composition reads crash data in its event branch |
| `crash-ssync` | **none**: owed per-variant 2b through `Compose.composeMobilityT` (hub task 350): the plain composition reads crash data in its event branch |
| `mobility-async` | **none**: owed per-variant 2b through `Compose.composeMobilityT` (hub task 350): the plain composition reads crash data in its event branch |
| `byzantine` | `model_byzantine` |

The variants with **no** model, and why:

* `crash-one-axis`: owed per-variant 2b through `Compose.composeMobilityT`
(hub task 350): the plain composition reads crash data in its event branch.
* `crash-ssync`: owed per-variant 2b through `Compose.composeMobilityT` (hub
task 350): the plain composition reads crash data in its event branch.
* `mobility-async`: owed per-variant 2b through `Compose.composeMobilityT`
(hub task 350): the plain composition reads crash data in its event branch.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.MutualVisibility.Models

end MobilityMatters.Survey.MutualVisibility.Models
