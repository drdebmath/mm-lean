module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `async_rigid_blind` of the family `scattering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Scattering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Randomized, ASYNC, rigid, weak multiplicity
detection, no vision needed" of the family `scattering`, as the survey records
them: `algorithm = randomized`, `body = point`, `faults = none`,
`movement = rigid`, `multiplicity = weak`, `opacity = transparent`. The axes
the variant does not record are the defaults of the family. -/
def axes_async_rigid_blind : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .none
  movement := .rigid
  multiplicity := .weak
  visibility := .limited 1
  opacity := .transparent
  faults := .none
  algorithm := .randomized
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Randomized, ASYNC, rigid, weak multiplicity
detection, no vision needed" of the family `scattering`: the robots, possibly
starting on common points, reach pairwise distinct points and stay there
([Dieudonne2009Scatter], §2). -/
def goal_async_rigid_blind : PlaneGoal where
  family := .scattering
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "Randomized, ASYNC,
rigid, weak multiplicity detection, no vision needed" of the family
`scattering`: one value file per axis of the model and the goal of the family,
read with the variant's goal record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_async_rigid_blind : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited.meaning 1
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal.meaning goal_async_rigid_blind

/-- The **model** of the variant "Randomized, ASYNC, rigid, weak multiplicity
detection, no vision needed" of the family `scattering`: the robots, possibly
starting on common points, reach pairwise distinct points and stay there
([Dieudonne2009Scatter], §2).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_async_rigid_blind goal_async_rigid_blind` of the
-- old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_async_rigid_blind : Model :=
  Assemble.Plane.Compose.composeT axes_async_rigid_blind goal_async_rigid_blind parts_async_rigid_blind rfl

/-- The team belongs to the instance. -/
theorem model_async_rigid_blind_teamAt (u : model_async_rigid_blind.Algo) (w : model_async_rigid_blind.World) :
    model_async_rigid_blind.teamAt u w = model_async_rigid_blind.team w := rfl

end MobilityMatters.Survey.Scattering.Models
