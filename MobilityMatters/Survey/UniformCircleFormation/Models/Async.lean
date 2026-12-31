module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `async` of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "ASYNC, oblivious, disoriented" of the family
`uniform-circle-formation`, as the survey records them: `body = point`,
`faults = none`, `opacity = transparent`, `visibility = unlimited`. The axes
the variant does not record are the defaults of the family. -/
def axes_async : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "ASYNC, oblivious, disoriented" of the family
`uniform-circle-formation`: the robots, starting on distinct points, reach the
vertices of a regular n-gon, one robot on each vertex, and stay there
([Flocchini2017Uniform], §2). -/
def goal_async : PlaneGoal where
  family := .uniformCircle
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "ASYNC, oblivious,
disoriented" of the family `uniform-circle-formation`: one value file per axis
of the model and the goal of the family, read with the variant's goal record
(the split of the engine by assumption, `scripts/plane_assumption_files.json`,
13 Nov 2026). -/
noncomputable def parts_async : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal.meaning goal_async

/-- The **model** of the variant "ASYNC, oblivious, disoriented" of the family
`uniform-circle-formation`: the robots, starting on distinct points, reach the
vertices of a regular n-gon, one robot on each vertex, and stay there
([Flocchini2017Uniform], §2).

**Source audit (hub task 321).** [Flocchini2017Uniform] (p.5): frames are
similarities with no common unit, orientation or handedness, possibly
changing every cycle: `frames = none`, unit variable; delta unknown:
`.nonRigid 1` (rescaling finding, task 254); the snapshot is a set of
points: `multiplicity = none`; distinct starts (p.5). [Mamino2016Square]
(p.2) uses the same model for n = 4.

* the goal measures `.rounds`; the survey measures ASYNC time in epochs,
  which no row reads yet (only `finite` bounds).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_async goal_async` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_async : Model :=
  Assemble.Plane.Compose.composeT axes_async goal_async parts_async rfl

/-- The team belongs to the instance. -/
theorem model_async_teamAt (u : model_async.Algo) (w : model_async.World) :
    model_async.teamAt u w = model_async.team w := rfl

/-- The **meanings of the assumptions** of the variant "ASYNC, oblivious,
disoriented" of the family `uniform-circle-formation` with **every start**
admitted: the parts `parts_async`, with the start condition of the goal
replaced by `True` (the robots may start on one point); the runs and the goal
reading are the variant's. -/
noncomputable def parts_async_anyStart : Assemble.Plane.Compose.Parts :=
  { parts_async with goal := { parts_async.goal with start := fun _ _ _ => True } }

/-- The **start sibling** of the model of the variant "ASYNC, oblivious,
disoriented" of the family `uniform-circle-formation` (`PLANE_START_SIBLINGS`,
hub task 115): the axes and the goal record of `model_async`, composed from
`parts_async_anyStart`, so every start is an instance, two robots on one point
included. `model_async` is unchanged. Only the row
`obligation_lb_Flocchini2017Uniform_async_0` is read over this model, on its
class of starts; the other rows of the variant are well-typed here and false
(a co-located start is admitted). -/
noncomputable def model_async_anyStart : Model :=
  Assemble.Plane.Compose.composeT axes_async goal_async parts_async_anyStart rfl

/-- **The co-located starts** of `model_async_anyStart`: two robots start at the same
point.  [Flocchini2017Uniform] p. 1: "we constructively prove that indeed the Uniform
Circle Formation problem is solvable for any initial configuration in which the robots
are in distinct locations, without any additional assumption (if two robots are in the
same location, the problem is easily seen to be unsolvable)"; p. 5: "The scheduler
also decides the robots' initial positions in the plane (i.e., at time t = 0), with the
only constraint that they must be n distinct locations (i.e., no two robots can occupy
the same location, initially)".  So the class lies outside `model_async` (whose starts
are distinct) and is the class of the paper's impossibility remark. -/
def colocatedStart (w : model_async_anyStart.World) : Prop :=
  ∃ i j : Fin w.1.1, i ≠ j ∧ w.1.2.start i = w.1.2.start j

end MobilityMatters.Survey.UniformCircleFormation.Models
