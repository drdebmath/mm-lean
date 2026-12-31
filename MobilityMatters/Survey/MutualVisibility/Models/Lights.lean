module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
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
# The model of the variant `lights` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Lights, SSYNC, rigid" of the family
`mutual-visibility`, as the survey records them: `body = point`,
`faults = none`, `memory = lights`, `movement = rigid`, `scheduler = ssync`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_lights : PlaneAxes where
  body := .point
  scheduler := .ssync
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

/-- The **goal** of the variant "Lights, SSYNC, rigid" of the family
`mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7). -/
def goal_lights : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant "Lights, SSYNC, rigid"
of the family `mutual-visibility`: one value file per axis of the model and
the goal of the family, read with the variant's goal record (the split of the
engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_lights : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_lights

/-- The **model** of the variant "Lights, SSYNC, rigid" of the family
`mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7).

**The assumptions of [DiLuna2017Mutual] §§1.1-1.2, 2.1 and
[Sharma2016Complete] §§1-2 pp. 327-330, and their Lean reading** (hub task
292, ruling of 25 Nov 2026).

* point robots at distinct points of the plane, opaque, anonymous,
  deterministic, one common algorithm, n not known: `body = point`,
  injective starts (`Function.Injective w.2.start`, family goal adapter),
  one program for every team written without the team size (`composeT`,
  `Knowledge.nothing` ); the known-n result of [DiLuna2017Mutual] Theorem
  1.1(a) is not read by any row;
* team sizes: [Sharma2016Complete] Theorem 1 p. 329 admits N ≥ 1; the
  model's `team = any` is n ≥ 2, a declared deviation (N = 1 is trivial, no
  extension; review finding 3); `M.size w = M.team w` on every admitted
  world because starts are injective;
* lights (LUMI), persistent and visible: `memory = lights`; the colour count
  is the program's palette (`Lights.meaning`);
* unlimited visibility, opaque robots: `visibility = unlimited`,
  `opacity = opaque`;
* private frames, no common axis, unit or handedness: `frames = none`
  (similarities, re-chosen at every Look; engine findings 'Frames are
  similarities' and PE-frames-per-activation);
* SSYNC, rigid moves: `scheduler = ssync`, `movement = rigid`; the sources'
  empty rounds ([Sharma2016Complete] §2 p. 330) are deleted without changing
  the trace at activations (the model's rounds are nonempty and fair,
  `Common/Schedule.lean` );
* time: full-team epochs (`EpochsBetween`; [Sharma2016Complete] p. 328: a
  round ends when "all robots have executed at least one complete LCM
  cycle"); [Sharma2016Complete] Theorem 5 p. 344 gives 13 rounds with 12
  colours, the row reads O(1);
* collisions: read at round ends only (two robots at one point,
  `NoCollisionOn`, `Family/MutualVisibility/Goal.lean` ); a mid-move
  crossing, as in a rigid simultaneous swap, is not checked, so the upper
  rows are weaker than (implied by) sources that forbid mid-move
  coincidence; [Sharma2016Complete] §1 p. 328 also forbids two robots
  heading to the same point;
* explicit, irrevocable termination ([DiLuna2017Mutual] §1.2 p. 5, §2.1 p.
  8): the round runs have no halt, and the goal
  `visibilityReading = terminating` reads `StoppedFrom`, weak termination in
  the sense of [DiLuna2017Mutual] fn. 1 p. 55 (finding PE-weak-termination);
  the upper rows stay STATED and are more demanding than the sources in this
  respect until the round-based halt of engine task #1405;
* NOT STATED: the one-colour lower bound [DiLuna2017Mutual] §7 p. 55
  (`RESULT_NOT_STATED` of `scripts/formalize.py` ); the colour optimality
  states its upper half only (`_upper`, `COLOUR_TIGHT_UPPER_ONLY`,
  `TightnessLedger.json` ); both restated after engine task #1405; the time
  optimality states its upper half only (repair 6);
* sanity facts (#292, checked in a scratch file, not in the library:
  `ownscratch/lane3/Task292Sanity.lean` ): the one-colour idle program meets
  the goal on an admitted team of two (`lights_met`), and fails on three
  collinear robots under the synchronous identity-frame run
  (`lights_not_all_solve`); to be redone with a halting idle program after
  #1405.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_lights goal_lights` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_lights : Model :=
  Assemble.Plane.Compose.composeT axes_lights goal_lights parts_lights rfl

/-- The team belongs to the instance. -/
theorem model_lights_teamAt (u : model_lights.Algo) (w : model_lights.World) :
    model_lights.teamAt u w = model_lights.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
