module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `async_weak` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "ASYNC with weak multiplicity detection" of
the family `gathering`, as the survey records them: `body = point`,
`faults = none`, `multiplicity = weak`, `opacity = transparent`,
`team = three-plus`, `visibility = unlimited`. The axes the variant does not
record are the defaults of the family. -/
def axes_async_weak : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .weak
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "ASYNC with weak multiplicity detection" of
the family `gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2). -/
def goal_async_weak : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "ASYNC with weak
multiplicity detection" of the family `gathering`: one value file per axis of
the model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_async_weak : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_async_weak
  startCondition := .distinct

/-- The **model** of the variant "ASYNC with weak multiplicity detection" of
the family `gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2).

**The assumptions of [Cieliebak2012Gathering] and their Lean reading** (hub
task 254, ruling of 19 Nov 2026): abstract p. 829, §1.3 pp. 830-832.

ASYNC read as the event runs (PE3: separate Look, Compute, progress and
arrive events, stale snapshots, the Look-time adversary choice used at
Compute); oblivious; no common coordinate system ("disoriented", p. 829):
`frames = none`, similarities (#123); weak multiplicity, "none, one, or more
than one" robot (`Multiplicity/Weak.lean` l. 24); non-rigid moves
(`.nonRigid 1`, equivalent to any δ under the variable unit, #45); any team
n > 2.

Start (PE1, hub task 374): the model's start condition is `.distinct`
(`Compose.Parts.startCondition` of `parts_async_weak`, set in the
generator's `PLANE_START_CONDITIONS` table): the robots start at pairwise
distinct positions, as the source's robots start "in distinct locations"
(§1.3 p. 832; proof of Thm 5.35, "since H is initial, it is still and plain
by definition"). So the result and the colours optimality are FAITHFUL
modulo PE3 (open: no upper-bound proof). The co-located starts, from which
gathering is impossible in general ([Agmon2006Fault] p. 58), are those of
the start sibling `model_async_weak_anyStart` (`PLANE_START_SIBLINGS`),
where both rows are refuted (`Survey/Gathering/Rows/AsyncWeak.lean`). The
result's time slot is `Bound.finite`. The epoch question is text only (no
epochs measure, #166).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_async_weak goal_async_weak` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_async_weak : Model :=
  Assemble.Plane.Compose.composeT axes_async_weak goal_async_weak parts_async_weak rfl

/-- The team belongs to the instance. -/
theorem model_async_weak_teamAt (u : model_async_weak.Algo) (w : model_async_weak.World) :
    model_async_weak.teamAt u w = model_async_weak.team w := rfl

/-- The **meanings of the assumptions** of the variant "ASYNC with weak
multiplicity detection" of the family `gathering` with **every start**
admitted: the parts `parts_async_weak`, with the start condition `.distinct`
of the variant reset to `.any` (`PLANE_START_CONDITIONS`, hub task 374) (the
robots may start on one point); the runs and the goal reading are the
variant's. -/
noncomputable def parts_async_weak_anyStart : Assemble.Plane.Compose.Parts :=
  { parts_async_weak with startCondition := .any }

/-- The **start sibling** of the model of the variant "ASYNC with weak
multiplicity detection" of the family `gathering` (`PLANE_START_SIBLINGS`, hub
task 115): the axes and the goal record of `model_async_weak`, composed from
`parts_async_weak_anyStart`, so every start is an instance, two robots on one
point included. `model_async_weak` keeps its start condition `.distinct`. Only
the theorems `RowsAsyncWeak.not_solves_all_multiplicity`,
`RowsAsyncWeak.not_solves_world4`,
`RowsAsyncWeak.not_obligation_optimal_colours_async_weak_anyStart`,
`RowsAsyncWeak.not_obligation_Cieliebak2012Gathering_async_weak_0_anyStart`
are read over this model, on its class of starts; the other rows of the
variant are well-typed here and false (a co-located start is admitted). -/
noncomputable def model_async_weak_anyStart : Model :=
  Assemble.Plane.Compose.composeT axes_async_weak goal_async_weak parts_async_weak_anyStart rfl

/-- **The co-located starts** of `model_async_weak_anyStart`: two robots start at the
same point.  [Cieliebak2012Gathering] §1.3 p. 832: the robots start "in distinct
locations" (`model_async_weak`, `startCondition := .distinct`); [Agmon2006Fault] p. 58:
gathering is impossible from more than one multiplicity point.  So the class lies
outside `model_async_weak`. -/
def colocatedStart_async_weak (w : model_async_weak_anyStart.World) : Prop :=
  ∃ i j : Fin w.1.1, i ≠ j ∧ w.1.2.start i = w.1.2.start j

end MobilityMatters.Survey.Gathering.Models
