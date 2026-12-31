module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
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
# The model of the variant `two_lights` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Rendezvous, full lights (LUMI), ASYNC,
non-rigid" of the family `gathering`, as the survey records them:
`body = point`, `faults = none`, `memory = lights`, `opacity = transparent`,
`team = two`, `visibility = unlimited`. The axes the variant does not record
are the defaults of the family. -/
def axes_two_lights : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Rendezvous, full lights (LUMI), ASYNC,
non-rigid" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2). -/
def goal_two_lights : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant "Rendezvous, full
lights (LUMI), ASYNC, non-rigid" of the family `gathering`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_two_lights : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_lights

/-- The **model** of the variant "Rendezvous, full lights (LUMI), ASYNC,
non-rigid" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2).

**The assumptions of [Heriban2018Optimally], [Viglietta2013Rendezvous] and
[Das2016Lights] and their Lean reading** (hub task 263, ruling of 22 Nov
2026).

Arbitrary initial colours (`PlaneArbitraryLights.composeT`), non-rigid ASYNC
event runs (PE3), unit variable and per-round similarity frames: at least
the adversary of [Heriban2018Optimally] §2 and [Viglietta2013Rendezvous] Thm
2.7 p.7 ("regardless of the colors in the initial configuration").
[Das2016Lights] Thm 3.3 p.9 is stated from preset WHITE, with
self-stabilisation claimed in §5 p.18; the arbitrary-colour model is at
least the source's adversary.

Heriban's "Gathered" test needs no multiplicity detection with two robots
and unlimited visibility: the other robot is at the observer's point iff the
view shows no other point.

The Das (4 colours) and Viglietta (3 colours) rows are PROVED as bounds
through Heriban's 2-colour Algorithm 1; Das's algorithm and Viglietta's
Algorithm 2 are not formalised. The class-L qualifier of Viglietta Thm 2.7
is not stated; a restricted row needs a class-L witness, and no class-L
definition exists for two-lights. The one-colour impossibility is weaker
than Viglietta Prop. 1.1 p.3 (rigid SSYNC); it is not vacuous (legacy
`_vacuous` name).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `PlaneArbitraryLights.assembleT axes_two_lights goal_two_lights`
-- of the old engine, by `rfl`
-- (`Assemble/Plane/ArbitraryLights/SplitCheck.lean`).
noncomputable def model_two_lights : Model :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.composeT axes_two_lights goal_two_lights parts_two_lights

/-- The variant's sources assume **arbitrary initial colours**, so its model
is composed and definitionally equal to `PlaneArbitraryLights.assembleT` (the
instance carries a colour for every robot). The model with the colours the
program chooses is kept here for the transfers
(`PlaneArbitraryLights.questionOnT_of_old`). -/
-- Composed from the files of the variant's own assumptions; it is the model
-- `assembleT axes_two_lights goal_two_lights` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_lights_program_lights : Model :=
  Assemble.Plane.Compose.composeT axes_two_lights goal_two_lights parts_two_lights rfl

/-- The team belongs to the instance. -/
theorem model_two_lights_teamAt (u : model_two_lights.Algo) (w : model_two_lights.World) :
    model_two_lights.teamAt u w = model_two_lights.team w := rfl

end MobilityMatters.Survey.Gathering.Models
