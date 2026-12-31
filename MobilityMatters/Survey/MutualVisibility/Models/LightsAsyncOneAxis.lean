module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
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
# The model of the variant `lights_async_one_axis` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Lights, ASYNC, non-rigid, one axis" of the
family `mutual-visibility`, as the survey records them: `body = point`,
`faults = none`, `frames = one-axis`, `memory = lights`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. A program may **terminate** (`PlaneAxes.terminate`;
routed from the source): [DiLuna2017Mutual] §1.2 p. 4: robots may terminate,
"after which they can no longer be activated"; p. 8: "When a robot has
terminated, it remains still forever, and its light remains the same color";
[Sharma2015Optimal] §§3, 6 pp. 203-204, 208: local termination;
[Poudel2021FaultTolerant] Theorem 1.1 p. 118: the robots terminate. -/
def axes_lights_async_one_axis : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .oneAxis
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  terminate := true

/-- The **goal** of the variant "Lights, ASYNC, non-rigid, one axis" of the
family `mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7). -/
def goal_lights_async_one_axis : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant "Lights, ASYNC,
non-rigid, one axis" of the family `mutual-visibility`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_lights_async_one_axis : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_lights_async_one_axis

/-- The **model** of the variant "Lights, ASYNC, non-rigid, one axis" of the
family `mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7).

**The assumptions of [DiLuna2017Mutual] §§1.2, 5.2, [Sharma2015Optimal] §2
pp. 199-200 and [Poudel2021FaultTolerant] §§1.1, 2 pp. 118, 120-122 (f = 0),
and their Lean reading** (hub task 292, ruling of 25 Nov 2026).

* point robots at distinct points of the plane, opaque, anonymous,
  deterministic, one common algorithm, n and δ not known: `body = point`,
  injective starts, one program for every team written without the team size
  (`composeT`, `Knowledge.nothing` ); `team = any` is n ≥ 2;
  [Poudel2021FaultTolerant] covers N ≥ 3 (`Bound.atLeast 3` in its row);
  `M.size w = M.team w` on every admitted world because starts are
  injective, so the row's O(`M.size`) is O(N) (review finding 5);
* lights (LUMI), initially Off: `memory = lights`, the colour count is the
  program's palette;
* unlimited visibility, opaque robots: `visibility = unlimited`,
  `opacity = opaque`;
* one common directed axis (North), units and the other direction private,
  reflection across the axis permitted: `frames = oneAxis`
  (`Plane/Frames.lean`), re-chosen at every Look (finding
  PE-frames-per-activation);
* ASYNC, non-rigid moves with an undisclosed minimum travel δ > 0: the event
  runs (look, compute, progress, arrive; `atomicAsync = false` ),
  `movement = nonRigid 1`; δ = 1 is the normalisation of engine finding
  'Non-rigid delta is fixed to 1' (hub task 254), not δ given to the
  program;
* time: full-team epochs (`EventCore.EpochOn`); [Poudel2021FaultTolerant]
  Lemma 5.7 p. 132: at most 2N + 1 epochs; its "each robot moves at most
  once" is not in the row (the row is weaker than the source there);
* collisions: two robots at one point at some event time (`NoCollisionOn` at
  every time); progress events may stop anywhere on a segment, so mid-move
  positions are sampled;
* explicit, irrevocable termination ([DiLuna2017Mutual] §1.2 p. 4, p. 8;
  [Sharma2015Optimal] §§3, 6; [Poudel2021FaultTolerant] Theorem 1.1):
  `terminate := true` (routed, hub task 292); fairness and epochs excuse
  halted robots (`eventAdmitted`, `EpochOn` ). The goal still reads
  stillness (`StoppedFrom`), not halting, until engine task #1405 (finding
  PE-weak-termination);
* NOT STATED: the one-colour lower bound [DiLuna2017Mutual] §7 p. 55
  (`RESULT_NOT_STATED` of `scripts/formalize.py` ); the colour optimality
  states its upper half only (`_upper`, `COLOUR_TIGHT_UPPER_ONLY`,
  `TightnessLedger.json` ); restated after engine task #1405; the time
  optimality is recorded unknown with no declaration;
* the open question (no axis agreement, [DiLuna2017Mutual] p. 56) is text
  only (NOT STATED in the tracker); its survey record waits for the source
  check of review finding 6;
* sanity facts (#292, checked in a scratch file, not in the library:
  `ownscratch/lane3/Task292Sanity.lean` ): the one-colour idle program meets
  the goal on an admitted team of two (`lights_one_axis_met`), and fails on
  three collinear robots in a fair event run
  (`lights_one_axis_not_all_solve`); to be redone with a halting idle
  program after #1405.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_lights_async_one_axis goal_lights_async_one_axis`
-- of the old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_lights_async_one_axis : Model :=
  Assemble.Plane.Compose.composeT axes_lights_async_one_axis goal_lights_async_one_axis parts_lights_async_one_axis rfl

/-- The team belongs to the instance. -/
theorem model_lights_async_one_axis_teamAt (u : model_lights_async_one_axis.Algo) (w : model_lights_async_one_axis.World) :
    model_lights_async_one_axis.teamAt u w = model_lights_async_one_axis.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
