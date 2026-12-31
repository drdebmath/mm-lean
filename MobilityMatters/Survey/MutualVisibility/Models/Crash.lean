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
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `crash` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Lights, one crash, SSYNC, rigid, compass" of
the family `mutual-visibility`, as the survey records them: `body = point`,
`faults = crash`, `frames = compass`, `memory = lights`, `movement = rigid`,
`scheduler = ssync`, `visibility = unlimited`. The axes the variant does not
record are the defaults of the family. -/
def axes_crash : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .lights
  frames := .compass
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .crash
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1

/-- The **goal** of the variant "Lights, one crash, SSYNC, rigid, compass" of
the family `mutual-visibility`: the correct robots never collide, reach a
configuration in which they see each other -- every robot, faulty or not, is
an obstacle -- and stop there; the correct set is read from the fault witness
of the run. -/
def goal_crash : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  gatheringKind := .correct
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant "Lights, one crash,
SSYNC, rigid, compass" of the family `mutual-visibility`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_crash : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_crash

/-- The **model** of the variant "Lights, one crash, SSYNC, rigid, compass" of
the family `mutual-visibility`: the correct robots never collide, reach a
configuration in which they see each other -- every robot, faulty or not, is
an obstacle -- and stop there; the correct set is read from the fault witness
of the run.

**The assumptions of [Aljohani2018Faults] and their Lean reading** (hub task
289, ruling of 23 Nov 2026): Theorem 1.1 p. 33, §2 p. 34, §8 p. 48.

* N ≥ 3 robots in distinct positions, N not known (p. 33): one program
  uniform across teams (`team = any`), injective starts; the rows read the
  team class N ≥ 3;
* lights, all robots Off at time 0 (§2 p. 34): `memory = lights`, the
  uniform initial light of the program;
* SSYNC (§2 p. 34): `scheduler = ssync` (`IsSSync`: a nonempty active set in
  every round, every robot active infinitely often);
* agreement on both axes and rigid moves (p. 33): `frames = compass`,
  `movement = rigid`; point robots with unlimited visibility that hide each
  other: `body = point`, `visibility = unlimited`, `opacity = opaque`;
* one crash fault (Theorem 1.1): `faults = crash`, budget f = 1; a crashed
  robot keeps its position and its light for ever (`CrashesAt`,
  `Common/Faults.lean` l. 132-135), as in §2 p. 34 ("stays stationary
  indefinitely ... its color remains as the color that it had at the time of
  crashing"); the goal is read for every crash witness of the run;
* **weaker than the source, mid-cycle crashes:** the source lets a robot
  crash "at any time during the LCM cycle" (§2 p. 34), so under rigid moves
  it may stop part-way along its path; `CrashesAt` freezes a robot only at a
  round boundary, at a point the program computed. The adversary of the
  model is weaker (engine-wide: the round engine has no intermediate
  positions);
* **weaker than the source, collisions:** Theorem 1.1 is "without
  collisions" (p. 33; §1 p. 33: paths may not cross), with every robot; the
  goal checks `NoCollisionOn S` over the correct robots `S` only
  (`Assemble/Plane/Assumptions/Family/MutualVisibility/Goal.lean` l. 68), so
  a correct robot may land on the point of a crashed robot.
  Collision-freedom over all robots for crash faults is filed for the engine
  queue (#289 C1); the rows are unchanged;
* the goal: the correct robots never collide, reach a configuration in which
  they see each other (every robot, crashed or not, is an obstacle) and stop
  (`visibilityReading = terminating`); time in rounds, the rows read finite
  time only (§8 p. 48);
* sanity facts (#289, `Survey/MutualVisibility/CrashSanity.lean` ): the idle
  program of two robots meets the goal on every admitted instance of team
  two (`crash_two_metT`), and the idle program of three robots fails on a
  collinear start (`crash_idle_not_solves`).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_crash goal_crash` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_crash : Model :=
  Assemble.Plane.Compose.composeT axes_crash goal_crash parts_crash rfl

/-- The team belongs to the instance. -/
theorem model_crash_teamAt (u : model_crash.Algo) (w : model_crash.World) :
    model_crash.teamAt u w = model_crash.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
