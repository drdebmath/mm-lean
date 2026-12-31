module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `two_fcom_rigid` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Rendezvous, external light (FCOM), ASYNC,
rigid" of the family `gathering`, as the survey records them: `body = point`,
`faults = none`, `memory = fcom`, `movement = rigid`, `opacity = transparent`,
`team = two`, `visibility = unlimited`. The axes the variant does not record
are the defaults of the family. The **unit of distance** of the frames is
`fixed` (`PlaneUnit`; not an assumption the survey records, routed from the
source): [Flocchini2016Constant] §2: "Each robot has its own coordinate system
and its own unit distance, which may differ from each other" (Algorithm 2
compares the two units); [Masuzawa2026Disorientation] Thm 10: "Under VD+FUD
and Rigid movement, NS-FCOM-6-color solves Rendezvous"; §2: under FUD "the
scaling factor of each robot's local coordinate system remains fixed
throughout the execution". A program may **keep** its light
(`PlaneAxes.keepLight`, FCOM `Keep`; routed from the source):
[Masuzawa2026Disorientation] §2.1: "In both FSTA and FCOM, Keep denotes the
empty update and leaves the entire light unchanged"; §2.4.1: "If u = Keep, it
performs no light update" (NS-FCOM-6-color, Thm 10). -/
def axes_two_fcom_rigid : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .fcom
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .fixed
  keepLight := true

/-- The **goal** of the variant "Rendezvous, external light (FCOM), ASYNC,
rigid" of the family `gathering`: all the robots meet at one point and stay
there ([Suzuki1999Formation], §2). -/
def goal_two_fcom_rigid : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant "Rendezvous, external
light (FCOM), ASYNC, rigid" of the family `gathering`: one value file per axis
of the model and the goal of the family, read with the variant's goal record
(the split of the engine by assumption, `scripts/plane_assumption_files.json`,
13 Nov 2026). -/
noncomputable def parts_two_fcom_rigid : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_fcom_rigid

/-- The **model** of the variant "Rendezvous, external light (FCOM), ASYNC,
rigid" of the family `gathering`: all the robots meet at one point and stay
there ([Suzuki1999Formation], §2).

**Frames of [Masuzawa2026Disorientation], [Flocchini2016Constant] and
[Otaka2026TwoState] and their Lean reading** (hub task 261, ruling of 22 Nov
2026).

Frames: per-round similarities with a fixed unit (`frames = none`, unit
`fixed` ). This is exactly [Masuzawa2026Disorientation] VD+FUD (§2), so the
PROVED Thm 10 row (6 colours) is at the source's strength.
[Flocchini2016Constant] §2 p.3-4 and [Otaka2026TwoState] §2 p.4 fix each
robot's frame; Otaka also assumes chirality and a shared unit. Against
Flocchini the PROVED Thm 15 row (12 colours) is stronger than the source. It
is proved as a bound through NS-FCOM-6-color, and Algorithm 2 is not
formalised. Against Otaka the PROVED two-colour impossibility is weaker than
Thm 1, since chirality is not assumed, frames change and units differ per
robot (plane engine finding: frames are similarities).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_two_fcom_rigid goal_two_fcom_rigid` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_fcom_rigid : Model :=
  Assemble.Plane.Compose.composeT axes_two_fcom_rigid goal_two_fcom_rigid parts_two_fcom_rigid rfl

/-- The team belongs to the instance. -/
theorem model_two_fcom_rigid_teamAt (u : model_two_fcom_rigid.Algo) (w : model_two_fcom_rigid.World) :
    model_two_fcom_rigid.teamAt u w = model_two_fcom_rigid.team w := rfl

end MobilityMatters.Survey.Gathering.Models
