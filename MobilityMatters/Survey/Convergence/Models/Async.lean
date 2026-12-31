module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Convergence.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `async` of the family `convergence`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Convergence.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "ASYNC, unlimited visibility" of the family
`convergence`, as the survey records them: `body = point`, `faults = none`,
`opacity = transparent`, `visibility = unlimited`. The axes the variant does
not record are the defaults of the family. The source fixes
`multiplicity = strong`, which the survey does **not record**
(`PlaneAxes.unrecorded`): [Cohen2005Gravitational] p. 1518: "This model allows
robots to detect multiplicities". -/
def axes_async : PlaneAxes where
  body := .point
  scheduler := .async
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

/-- The **goal** of the variant "ASYNC, unlimited visibility" of the family
`convergence`: the robots get arbitrarily close to one common limit point
([Cohen2005Gravitational], §1.1). -/
def goal_async : PlaneGoal where
  family := .convergence
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "ASYNC, unlimited
visibility" of the family `convergence`: one value file per axis of the model
and the goal of the family, read with the variant's goal record (the split of
the engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026).
-/
noncomputable def parts_async : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Convergence.Goal.meaning goal_async

/-- The **model** of the variant "ASYNC, unlimited visibility" of the family
`convergence`: the robots get arbitrarily close to one common limit point
([Cohen2005Gravitational], §1.1).

**The model of [Cohen2005Gravitational] (§1.2, pp. 1517-1519; §2, Theorem
2.9, p. 1523) and its reading here.**

* point robots; the *Look* returns the locations of all the robots:
  `body = point`, `visibility = unlimited`, `opacity = transparent`;
* "fully asynchronous (ASYNC)": a robot may take its measurements while
  other robots are moving, and every robot is activated infinitely often:
  `scheduler = async`, read as the **event runs** (separate *Look*,
  *Compute*, *Move* events, stale snapshots, robots seen while moving;
  fairness = infinitely many completed cycles);
* oblivious, the only input of the *Compute* is the current configuration,
  no light: `memory = oblivious` (0 colours);
* "This model allows robots to detect multiplicities" (p. 1518):
  `multiplicity = strong`, fixed by the source and **not recorded by the
  survey** (`PlaneAxes.unrecorded`);
* each robot has a private coordinate system, and the centre of gravity is
  invariant under any linear map: `frames = none` with the variable unit;
  the model lets the adversary choose any similarity (reflections included)
  at every *Look*, a subset of the paper's linear maps, so a result proved
  here for some algorithm is implied by the paper's for the same algorithm
  and is not stronger than it;
* a robot may stop before its destination ("sudden stops") but moves at
  least a distance `S` unknown to the robots: `movement = non-rigid`
  (`.nonRigid 1`, the program cannot read `δ` under the variable unit);
* the *Compute* is the same deterministic algorithm for all the robots,
  which are identical: `algorithm = deterministic`, `ids = anonymous`;
* failure-free (Theorem 2.9; crash faults are §4): `faults = none`, fault
  budget `0`;
* any start, two robots may share a point (`Family/Convergence/Goal.lean`);
* the goal: the robots converge to one common limit point, the goal
  `Specs.Converges` of `Survey/Convergence/Goal.lean` on the positions of
  the run; the goal from the time `T` on is the convergence of the tail from
  `T`, which holds exactly when the run converges, so the time bound `0` is
  solvability; "finite" time is read as solvability, a numeric time row over
  this model is **not stated**, and the epoch measure of convergence to
  accuracy `ε` is PENDING.

**Not expressible:** the space of any dimension `d` of the paper ("any
number of dimensions"); the model is the plane, `d = 2` only.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions
-- (`scripts/plane_assumption_files.json`); the family was added after the old
-- engine was retired (hub task 123, 17 Nov 2026), so there is no old model to
-- compare it with.
noncomputable def model_async : Model :=
  Assemble.Plane.Compose.composeT axes_async goal_async parts_async rfl

/-- The team belongs to the instance. -/
theorem model_async_teamAt (u : model_async.Algo) (w : model_async.World) :
    model_async.teamAt u w = model_async.team w := rfl

end MobilityMatters.Survey.Convergence.Models
