module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Assemble.Plane.ArbitraryLights.Compose
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `lights_ssync_selfstab` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Self-stabilizing gathering, full lights,
SSYNC, strong multiplicity detection" of the family `gathering`, as the survey
records them: `body = point`, `faults = none`, `memory = lights`,
`movement = rigid`, `multiplicity = strong`, `opacity = transparent`,
`scheduler = ssync`, `visibility = unlimited`. The axes the variant does not
record are the defaults of the family. -/
def axes_lights_ssync_selfstab : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .lights
  frames := .none
  movement := .rigid
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Self-stabilizing gathering, full lights,
SSYNC, strong multiplicity detection" of the family `gathering`: all the
robots meet at one point and stay there ([Suzuki1999Formation], §2). -/
def goal_lights_ssync_selfstab : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "Self-stabilizing
gathering, full lights, SSYNC, strong multiplicity detection" of the family
`gathering`: one value file per axis of the model and the goal of the family,
read with the variant's goal record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_lights_ssync_selfstab : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_lights_ssync_selfstab

/-- The **model** of the variant "Self-stabilizing gathering, full lights,
SSYNC, strong multiplicity detection" of the family `gathering`: all the
robots meet at one point and stay there ([Suzuki1999Formation], §2).

**The assumptions of [Bonnet2026Deterministic] and their Lean reading** (hub
task 260, ruling of 22 Nov 2026).

[Bonnet2026Deterministic] abstract (HAL p.2): SSYNC, any number of robots,
deterministic, no chirality, "starting from an arbitrary initial
configuration that may even be bivalent", one bit of light "arbitrarily (and
adversarially) set in the initial configuration" (self-stabilizing), strong
multiplicity detection and rigid moves (Sect. 2). Lean: SSYNC, `.rigid`,
`multiplicity = strong`, frames = none (per-round similarities, a stronger
adversary: plane engine finding), arbitrary start lights
(ARBITRARY_LIGHT_VARIANTS, `PlaneArbitraryLights.assembleT` ), every team n
>= 2.

Status: the result row and the colour optimality are PROVED for team two
only (SelfStabTeamTwo.lean l.554, l.578: Algorithm 1 of
[Heriban2018Optimally] through the support of the strong-multiplicity view,
not Bonnet's algorithm); the every-n algorithm is not formalised. The
one-colour lower bound ([Suzuki1999Formation] Thm 3.1, PDF p.7, n = 2) is
PROVED (l.564). The ASYNC open question (Sect. 5, PDF p.16) is NOT STATED
(the variant is SSYNC).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model
-- `PlaneArbitraryLights.assembleT axes_lights_ssync_selfstab goal_lights_ssync_selfstab`
-- of the old engine, by `rfl`
-- (`Assemble/Plane/ArbitraryLights/SplitCheck.lean`).
noncomputable def model_lights_ssync_selfstab : Model :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.composeT axes_lights_ssync_selfstab goal_lights_ssync_selfstab parts_lights_ssync_selfstab

/-- The variant's sources assume **arbitrary initial colours**, so its model
is composed and definitionally equal to `PlaneArbitraryLights.assembleT` (the
instance carries a colour for every robot). The model with the colours the
program chooses is kept here for the transfers
(`PlaneArbitraryLights.questionOnT_of_old`). -/
-- Composed from the files of the variant's own assumptions; it is the model
-- `assembleT axes_lights_ssync_selfstab goal_lights_ssync_selfstab` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_lights_ssync_selfstab_program_lights : Model :=
  Assemble.Plane.Compose.composeT axes_lights_ssync_selfstab goal_lights_ssync_selfstab parts_lights_ssync_selfstab rfl

/-- The team belongs to the instance. -/
theorem model_lights_ssync_selfstab_teamAt (u : model_lights_ssync_selfstab.Algo) (w : model_lights_ssync_selfstab.World) :
    model_lights_ssync_selfstab.teamAt u w = model_lights_ssync_selfstab.team w := rfl

end MobilityMatters.Survey.Gathering.Models
