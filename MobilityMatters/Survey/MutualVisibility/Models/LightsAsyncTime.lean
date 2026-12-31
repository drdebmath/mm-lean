module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `lights_async_time` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Lights, ASYNC, rigid" of the family
`mutual-visibility`, as the survey records them: `body = point`,
`faults = none`, `memory = lights`, `movement = rigid`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. A program may **terminate** (`PlaneAxes.terminate`;
routed from the source): [DiLuna2017Mutual] §1.2 p. 4: robots may terminate,
"after which they can no longer be activated"; p. 8: "When a robot has
terminated, it remains still forever, and its light remains the same color";
[Sharma2015Optimal] p. 8: "A robot ri terminates at round k and does not move
in future rounds"; [Sharma2021Constant] p. 10: "Action 3: Terminate". -/
def axes_lights_async_time : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  terminate := true

/-- The **goal** of the variant "Lights, ASYNC, rigid" of the family
`mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7). -/
def goal_lights_async_time : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant "Lights, ASYNC, rigid"
of the family `mutual-visibility`: one value file per axis of the model and
the goal of the family, read with the variant's goal record (the split of the
engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_lights_async_time : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_lights_async_time

/-- The **model** of the variant "Lights, ASYNC, rigid" of the family
`mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7).

**The assumptions of [DiLuna2017Mutual] §2 p. 8, [Sharma2015Optimal] §2,
[Sharma2017Logarithmic] §II and [Sharma2021Constant] §2, and their Lean
reading** (hub task 293, ruling of 25 Nov 2026).

* point robots in distinct positions, n not known: `body = point`, injective
  starts, one program uniform across teams (`team = any`); unlimited
  visibility, robots hide each other: `visibility = unlimited`,
  `opacity = opaque`;
* lights (LUMI): `memory = lights`, the colour count is the program's
  palette;
* ASYNC, rigid moves ("in motion cannot be stopped", [Sharma2017Logarithmic]
  p. 2): the event runs (look, compute, progress along the segment, arrive
  at the target), `movement = rigid`; robots may be seen mid-move; no
  agreement on axes (`frames = none`);
* explicit termination (a terminated robot stays still with its light,
  [DiLuna2017Mutual] p. 8): `terminate := true` (routed, #293 F1(a));
  fairness and epochs excuse halted robots (`eventAdmitted`, `EpochOn` ).
  The goal still reads stillness (`StoppedFrom`), not halting, until engine
  task #1405 (finding PE-weak-termination);
* collisions: two robots at one point at some event time (`NoCollisionOn` at
  every time); the sources' collision also forbids crossing paths
  ([Sharma2017Logarithmic] p. 2), so the model's requirement is weaker and
  implied by theirs;
* time: epochs (`Parts.events.timeBound`, `EpochOn` ), "the smallest number
  of rounds within which each robot is guaranteed to be activated at least
  once" ([Sharma2021Constant] p. 6); the goal record's `measure := .rounds`
  is not read;
* NOT STATED: the one-colour lower bound [DiLuna2017Mutual] §7 p. 55
  (reviewed table `RESULT_NOT_STATED` of `scripts/formalize.py` ): it needs
  irrevocable termination, and under the model's weak termination it is the
  question fn. 1 p. 55 calls open; the colour optimality states its upper
  half only (`_upper`, `TightnessLedger.json` ); restated after engine task
  #1405;
* sanity facts (#293, checked in a scratch file, not in the library:
  `ownscratch/lane2/Task293Sanity.lean` ): the idle program meets the goal
  on team two (`TeamTwo.claim_two`), and fails on three collinear robots
  (`async_time_not_all_solve`); to be redone with a halting idle program
  after #1405.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_lights_async_time goal_lights_async_time` of the
-- old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_lights_async_time : Model :=
  Assemble.Plane.Compose.composeT axes_lights_async_time goal_lights_async_time parts_lights_async_time rfl

/-- The team belongs to the instance. -/
theorem model_lights_async_time_teamAt (u : model_lights_async_time.Algo) (w : model_lights_async_time.World) :
    model_lights_async_time.teamAt u w = model_lights_async_time.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
