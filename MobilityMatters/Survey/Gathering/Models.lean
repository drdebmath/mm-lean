module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Formalization.Claims.Gathering
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Gathering.Models.AsyncWeak
public import MobilityMatters.Survey.Gathering.Models.NoMultiplicity
public import MobilityMatters.Survey.Gathering.Models.TwoSsync
public import MobilityMatters.Survey.Gathering.Models.Homonymous
public import MobilityMatters.Survey.Gathering.Models.Crash
public import MobilityMatters.Survey.Gathering.Models.CrashOneAxisOpaque
public import MobilityMatters.Survey.Gathering.Models.ByzantineSsync
public import MobilityMatters.Survey.Gathering.Models.Fsync
public import MobilityMatters.Survey.Gathering.Models.ByzantineFsync
public import MobilityMatters.Survey.Gathering.Models.LimitedCompass
public import MobilityMatters.Survey.Gathering.Models.LimitedCompassRigid
public import MobilityMatters.Survey.Gathering.Models.LimitedOneAxis
public import MobilityMatters.Survey.Gathering.Models.LimitedFsync
public import MobilityMatters.Survey.Gathering.Models.TwoLights
public import MobilityMatters.Survey.Gathering.Models.TwoFcomSsync
public import MobilityMatters.Survey.Gathering.Models.TwoFcom
public import MobilityMatters.Survey.Gathering.Models.TwoFcomRigid
public import MobilityMatters.Survey.Gathering.Models.TwoFsta
public import MobilityMatters.Survey.Gathering.Models.TwoFstaRigid
public import MobilityMatters.Survey.Gathering.Models.TwoFstaAsync
public import MobilityMatters.Survey.Gathering.Models.TwoLightsCrash
public import MobilityMatters.Survey.Gathering.Models.LightsSsync
public import MobilityMatters.Survey.Gathering.Models.LightsAsync
public import MobilityMatters.Survey.Gathering.Models.LightsSsyncSelfstab
public import MobilityMatters.Survey.Gathering.Models.FcomSsync
public import MobilityMatters.Survey.Gathering.Models.FstaSsync
public import MobilityMatters.Survey.Gathering.Models.FcomSequential
public import MobilityMatters.Survey.Gathering.Models.Assumptions.AsyncWeak
public import MobilityMatters.Survey.Gathering.Models.Assumptions.NoMultiplicity
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.Homonymous
public import MobilityMatters.Survey.Gathering.Models.Assumptions.Crash
public import MobilityMatters.Survey.Gathering.Models.Assumptions.CrashOneAxisOpaque
public import MobilityMatters.Survey.Gathering.Models.Assumptions.ByzantineSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.Fsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.ByzantineFsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedCompass
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedCompassRigid
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedOneAxis
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedFsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoLights
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFcomSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFcom
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFcomRigid
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFsta
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFstaRigid
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFstaAsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoLightsCrash
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsAsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsSsyncSelfstab
public import MobilityMatters.Survey.Gathering.Models.Assumptions.FcomSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.FstaSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.FcomSequential
public import MobilityMatters.Survey.Gathering.Models.DefectedDistanceSsync
public import MobilityMatters.Survey.Gathering.Models.Assumptions.DefectedDistanceSsync
public import MobilityMatters.Survey.Gathering.Models.DefectedFsyncNonRigid
public import MobilityMatters.Survey.Gathering.Models.Assumptions.DefectedFsyncNonRigid

@[expose] public section


/-!
# The models of the variants of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`. For every variant of the
family, this file assembles the **model** of the variant -- the axes the
survey records for it, and the goal of the family -- and checks that the
assumptions of the assembled model are the ones the survey records
(`Claims.gathering.assumptions_<variant>`).

The goal of the family is all the robots meet at one point and stay there
([Suzuki1999Formation], §2). The assembler of the model
`MobilityMatters.Assemble.Plane` reads it from
`MobilityMatters/Survey/Gathering/Goal.lean`.

The variants of the family, and the model of each:

| variant | the model |
|---|---|
| `async-weak` | `model_async_weak` |
| `no-multiplicity` | `model_no_multiplicity` |
| `two-ssync` | `model_two_ssync` |
| `homonymous` | `model_homonymous` |
| `crash` | `model_crash` |
| `crash-async-restricted` | **none**: the assembler has no axis `start` |
| `crash-one-axis-opaque` | `model_crash_one_axis_opaque` |
| `byzantine-ssync` | `model_byzantine_ssync` |
| `fsync` | `model_fsync` |
| `byzantine-fsync` | `model_byzantine_fsync` |
| `byzantine-round-robin` | **none**: the assembler has no value `round-robin` for the axis `scheduler` |
| `limited-compass` | `model_limited_compass` |
| `limited-compass-rigid` | `model_limited_compass_rigid` |
| `limited-one-axis` | `model_limited_one_axis` |
| `limited-fsync` | `model_limited_fsync` |
| `two-lights` | `model_two_lights` |
| `two-fcom-ssync` | `model_two_fcom_ssync` |
| `two-fcom` | `model_two_fcom` |
| `two-fcom-rigid` | `model_two_fcom_rigid` |
| `two-fsta` | `model_two_fsta` |
| `two-fsta-rigid` | `model_two_fsta_rigid` |
| `two-fsta-async` | `model_two_fsta_async` |
| `two-lights-crash` | `model_two_lights_crash` |
| `two-lights-mobility` | **none**: owed per-variant 2b through `Compose.composeMobilityT` (hub task 350): the plain composition reads crash data in its event branch |
| `lights-mobility-opaque` | **none**: owed per-variant 2b through `Compose.composeMobilityT` (hub task 350): the plain composition reads crash data in its event branch |
| `lights-ssync` | `model_lights_ssync` |
| `lights-async` | `model_lights_async` |
| `lights-ssync-selfstab` | `model_lights_ssync_selfstab` |
| `fcom-ssync` | `model_fcom_ssync` |
| `fsta-ssync` | `model_fsta_ssync` |
| `fcom-sequential` | `model_fcom_sequential` |
| `fat-few` | **none**: the assembler does not have the goal of the fat gathering yet |
| `fat` | **none**: the assembler does not have the goal of the fat gathering yet |
| `fat-transparent` | **none**: the assembler does not have the goal of the fat gathering yet |
| `defected-fsync` | **none**: the value `adversarial-defected` of the axis `view` is not implemented: the plane engine's Look shows every robot in sight (`sightPositions`); a defected view [Kim2023Gathering], in which only K robots are seen, is not modelled |
| `defected-fsync-non-rigid` | **none**: the value `points-defected` of the axis `view` is not implemented: the plane engine's Look shows every robot in sight (`sightPositions`); a defected view [Kim2023Gathering], in which only K robots are seen, is not modelled |
| `defected-distance-fsync` | **none**: the value `distance-defected` of the axis `view` is not implemented: the plane engine's Look shows every robot in sight (`sightPositions`); a defected view [Kim2023Gathering], in which only K robots are seen, is not modelled |
| `defected-distance-ssync` | **none**: the value `distance-defected` of the axis `view` is not implemented: the plane engine's Look shows every robot in sight (`sightPositions`); a defected view [Kim2023Gathering], in which only K robots are seen, is not modelled |
| `defected-adversarial-one-axis` | **none**: the value `points-defected` of the axis `view` is not implemented: the plane engine's Look shows every robot in sight (`sightPositions`); a defected view [Kim2023Gathering], in which only K robots are seen, is not modelled |

The variants with **no** model, and why:

* `crash-async-restricted`: the assembler has no axis `start`.
* `byzantine-round-robin`: the assembler has no value `round-robin` for the
axis `scheduler`.
* `two-lights-mobility`: owed per-variant 2b through
`Compose.composeMobilityT` (hub task 350): the plain composition reads crash
data in its event branch.
* `lights-mobility-opaque`: owed per-variant 2b through
`Compose.composeMobilityT` (hub task 350): the plain composition reads crash
data in its event branch.
* `fat-few`: the assembler does not have the goal of the fat gathering yet.
* `fat`: the assembler does not have the goal of the fat gathering yet.
* `fat-transparent`: the assembler does not have the goal of the fat
gathering yet.
* `defected-fsync`: the value `adversarial-defected` of the axis `view` is
not implemented: the plane engine's Look shows every robot in sight
(`sightPositions`); a defected view [Kim2023Gathering], in which only K
robots are seen, is not modelled.
* `defected-fsync-non-rigid`: the value `points-defected` of the axis `view`
is not implemented: the plane engine's Look shows every robot in sight
(`sightPositions`); a defected view [Kim2023Gathering], in which only K
robots are seen, is not modelled.
* `defected-distance-fsync`: the value `distance-defected` of the axis
`view` is not implemented: the plane engine's Look shows every robot in
sight (`sightPositions`); a defected view [Kim2023Gathering], in which only
K robots are seen, is not modelled.
* `defected-distance-ssync`: the value `distance-defected` of the axis
`view` is not implemented: the plane engine's Look shows every robot in
sight (`sightPositions`); a defected view [Kim2023Gathering], in which only
K robots are seen, is not modelled.
* `defected-adversarial-one-axis`: the value `points-defected` of the axis
`view` is not implemented: the plane engine's Look shows every robot in
sight (`sightPositions`); a defected view [Kim2023Gathering], in which only
K robots are seen, is not modelled.

The check is the theorem `model_<variant>_assumptions`: the assumptions of the
model are the ones of the survey, so the model is the model of *that* variant.
-/


namespace MobilityMatters.Survey.Gathering.Models

end MobilityMatters.Survey.Gathering.Models
