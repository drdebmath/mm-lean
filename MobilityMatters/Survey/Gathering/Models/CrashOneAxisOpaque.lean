module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `crash_one_axis_opaque` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Crash faults, one common axis, opaque robots"
of the family `gathering`, as the survey records them: `body = point`,
`faults = crash`, `frames = one-axis`, `opacity = opaque`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_crash_one_axis_opaque : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .oneAxis
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .crash
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1
  crashAllButOne := true
  recorded := ["opacity"]

/-- The **goal** of the variant "Crash faults, one common axis, opaque robots"
of the family `gathering`: the correct robots meet at one point and remain
there; the correct set is read from the fault witness of the run. -/
def goal_crash_one_axis_opaque : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .any
  gatheringKind := .correct

/-- The **meanings of the assumptions** of the variant "Crash faults, one
common axis, opaque robots" of the family `gathering`: one value file per axis
of the model and the goal of the family, read with the variant's goal record
(the split of the engine by assumption, `scripts/plane_assumption_files.json`,
13 Nov 2026). -/
noncomputable def parts_crash_one_axis_opaque : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_crash_one_axis_opaque

/-- The **model** of the variant "Crash faults, one common axis, opaque
robots" of the family `gathering`: the correct robots meet at one point and
remain there; the correct set is read from the fault witness of the run.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_crash_one_axis_opaque goal_crash_one_axis_opaque`
-- of the old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_crash_one_axis_opaque : Model :=
  Assemble.Plane.Compose.composeT axes_crash_one_axis_opaque goal_crash_one_axis_opaque parts_crash_one_axis_opaque rfl

/-- The team belongs to the instance. -/
theorem model_crash_one_axis_opaque_teamAt (u : model_crash_one_axis_opaque.Algo) (w : model_crash_one_axis_opaque.World) :
    model_crash_one_axis_opaque.teamAt u w = model_crash_one_axis_opaque.team w := rfl

end MobilityMatters.Survey.Gathering.Models
