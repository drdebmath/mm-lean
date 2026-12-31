module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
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
# The model of the variant `lights_fsync_chirality` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Lights, FSYNC, rigid, chirality" of the
family `mutual-visibility`, as the survey records them: `body = point`,
`faults = none`, `frames = chirality`, `memory = lights`, `movement = rigid`,
`scheduler = fsync`, `visibility = unlimited`. The axes the variant does not
record are the defaults of the family. -/
def axes_lights_fsync_chirality : PlaneAxes where
  body := .point
  scheduler := .fsync
  memory := .lights
  frames := .chirality
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Lights, FSYNC, rigid, chirality" of the
family `mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7). -/
def goal_lights_fsync_chirality : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant "Lights, FSYNC, rigid,
chirality" of the family `mutual-visibility`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_lights_fsync_chirality : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_lights_fsync_chirality

/-- The **model** of the variant "Lights, FSYNC, rigid, chirality" of the
family `mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7).

**The assumptions of [Vaidyanathan2015Log] §IV and their Lean reading** (hub
task 293, ruling of 25 Nov 2026).

* point robots in distinct positions, N ≥ 4 (Theorem 11, p. 10), N not
  known: one program uniform across teams, injective starts; the row reads
  the team class N ≥ 4;
* lights, 12 colours (Theorem 11): `memory = lights`;
* FSYNC: the round runs, every robot active in every round; time in rounds
  (= epochs under FSYNC);
* chirality (common handedness; rotation and unit free):
  `frames = chirality` (`Frames.Chirality`);
* rigid moves ("cannot be stopped (by an adversary)", p. 1):
  `movement = rigid`;
* collisions: read at round ends only (two robots at one point); crossing
  paths allowed, as in the source (p. 2: "we allow the paths of two robots
  to cross if their destinations are different"; collision = same
  destination, p. 1);
* termination: all robots end Phase 2 in the same round (p. 4), so a final
  configuration standing still for ever is the source's termination; the
  goal reads `StoppedFrom` (no change, #293);
* sanity facts (#293, checked in a scratch file, not in the library:
  `ownscratch/lane2/Task293Sanity.lean` ): the idle program meets the goal
  on team two (`TeamTwo.claim_two`), and fails on three collinear robots
  (`fsync_chirality_not_all_solve`).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model
-- `assembleT axes_lights_fsync_chirality goal_lights_fsync_chirality` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_lights_fsync_chirality : Model :=
  Assemble.Plane.Compose.composeT axes_lights_fsync_chirality goal_lights_fsync_chirality parts_lights_fsync_chirality rfl

/-- The team belongs to the instance. -/
theorem model_lights_fsync_chirality_teamAt (u : model_lights_fsync_chirality.Algo) (w : model_lights_fsync_chirality.World) :
    model_lights_fsync_chirality.teamAt u w = model_lights_fsync_chirality.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
