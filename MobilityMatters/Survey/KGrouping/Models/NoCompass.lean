module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `no_compass` of the family `k-grouping`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.KGrouping.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "$k$ equal groups, no common orientation,
deterministic" of the family `k-grouping`, as the survey records them:
`body = point`, `faults = none`, `opacity = transparent`, `scheduler = fsync`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The source fixes `multiplicity = strong`, which the
survey does **not record** (`PlaneAxes.unrecorded`): [Efrima2009Partition] p.
1356: "it is assumed that a robot can tell the number of robots residing in
the same point". -/
def axes_no_compass : PlaneAxes where
  body := .point
  scheduler := .fsync
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unrecorded := ["multiplicity"]

/-- The **goal** of the variant "$k$ equal groups, no common orientation,
deterministic" of the family `k-grouping`: the robots, starting on distinct
points, split into k groups of n/k robots that converge, the groups staying
more than 2η apart ([Efrima2009Partition], §1). -/
def goal_no_compass : PlaneGoal where
  family := .kGrouping
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "$k$ equal groups, no
common orientation, deterministic" of the family `k-grouping`: one value file
per axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_no_compass : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal.meaning goal_no_compass

/-- The **model** of the variant "$k$ equal groups, no common orientation,
deterministic" of the family `k-grouping`: the robots, starting on distinct
points, split into k groups of n/k robots that converge, the groups staying
more than 2η apart ([Efrima2009Partition], §1).

**The model of [Efrima2009Partition] (§1, pp. 1356-1357; §3, Proposition
3.3, p. 1366) and its reading here.**

* point robots that "do not obstruct each other's visibility":
  `body = point`, `opacity = transparent`;
* "unlimited visibility": `visibility = unlimited`;
* oblivious, indistinguishable, no explicit communication:
  `memory = oblivious`, `ids = anonymous`, no light;
* "a robot can tell the number of robots residing in the same point" (p.
  1356): `multiplicity = strong`, fixed by the source and **not recorded by
  the survey** (`PlaneAxes.unrecorded`);
* no compass, "There are no common axes", and no common unit or origin (p.
  1356): `frames = none` (any similarity, reflections included) with the
  variable unit; the paper does not say whether a robot's coordinate system
  persists from one cycle to the next, and the model lets the adversary
  choose it at every Look (a proof of Proposition 3.3 may use fixed frames,
  which are among its choices);
* a move may stop early but covers at least a distance `s` unknown to the
  robots: `movement = non-rigid` (`.nonRigid 1`);
* FSYNC (Proposition 3.3): `scheduler = fsync`;
* failure-free (p. 1366): `faults = none`, fault budget `0`;
* deterministic: `algorithm = deterministic`;
* the input integer `k` (p. 1357, "Input: ... and an integer k"): the number
  of points of the instance's pattern, which the program reads; the start
  condition requires the pattern to be `k` copies of the origin, so the
  robots learn `k` and nothing else (`Family/KGrouping/Goal.lean`);
* non-overlap, "No two robots have the same initial position" (p. 1357): the
  start condition requires distinct starts;
* `k` divides `n`, and `1 < k < n` (Proposition 3.3, `k > 1` ): **not** in
  the model; the class `Survey.KGrouping.Instance.ManyGroups` that a row
  binds as its parameter `instances`;
* the goal `Partition(n, k)` (p. 1357):
  `Survey.KGrouping.GoalPartition k (n / k)` on the positions of the run; a
  convergence has no finishing time, so the goal from any time on is the
  same goal.

Every assumption of the source is expressed; none is marked not expressible.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions
-- (`scripts/plane_assumption_files.json`); the family was added after the old
-- engine was retired (hub task 122, 17 Nov 2026), so there is no old model to
-- compare it with.
noncomputable def model_no_compass : Model :=
  Assemble.Plane.Compose.composeT axes_no_compass goal_no_compass parts_no_compass rfl

/-- The team belongs to the instance. -/
theorem model_no_compass_teamAt (u : model_no_compass.Algo) (w : model_no_compass.World) :
    model_no_compass.teamAt u w = model_no_compass.team w := rfl

end MobilityMatters.Survey.KGrouping.Models
