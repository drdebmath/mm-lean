module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `byzantine` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Lights, one Byzantine robot" of the family
`mutual-visibility`, as the survey records them: `body = point`,
`frames = compass`, `memory = lights`, `movement = rigid`,
`scheduler = ssync`, `visibility = unlimited`. The axes the variant does not
record are the defaults of the family. The variant records no `faults`, so the
family's default applies: `faults = byzantine` (`PLANE_DEFAULTS`), fault
budget `f = 1`. A fault-free source needs `faults = none` in the survey data
or a reviewed `PLANE_UNRECORDED_FIXED` axis (engine finding
PE-faults-default). -/
def axes_byzantine : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .lights
  frames := .compass
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .byzantine
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1

/-- The **goal** of the variant "Lights, one Byzantine robot" of the family
`mutual-visibility`: the correct robots never collide, reach a configuration
in which they see each other -- every robot, faulty or not, is an obstacle --
and stop there; the correct set is read from the fault witness of the run. -/
def goal_byzantine : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  gatheringKind := .correct
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant "Lights, one Byzantine
robot" of the family `mutual-visibility`: one value file per axis of the model
and the goal of the family, read with the variant's goal record (the split of
the engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026).
-/
noncomputable def parts_byzantine : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_byzantine

/-- The **model** of the variant "Lights, one Byzantine robot" of the family
`mutual-visibility`: the correct robots never collide, reach a configuration
in which they see each other -- every robot, faulty or not, is an obstacle --
and stop there; the correct set is read from the fault witness of the run.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_byzantine goal_byzantine` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_byzantine : Model :=
  Assemble.Plane.Compose.composeT axes_byzantine goal_byzantine parts_byzantine rfl

/-- The team belongs to the instance. -/
theorem model_byzantine_teamAt (u : model_byzantine.Algo) (w : model_byzantine.World) :
    model_byzantine.teamAt u w = model_byzantine.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
