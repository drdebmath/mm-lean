module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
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
# The model of the variant `fsta_ssync` of the family `mutual-visibility`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Finite state, SSYNC, non-rigid" of the family
`mutual-visibility`, as the survey records them: `body = point`,
`faults = none`, `memory = fsta`, `scheduler = ssync`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_fsta_ssync : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .fsta
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Finite state, SSYNC, non-rigid" of the family
`mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7). -/
def goal_fsta_ssync : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant "Finite state, SSYNC,
non-rigid" of the family `mutual-visibility`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_fsta_ssync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning goal_fsta_ssync

/-- The **model** of the variant "Finite state, SSYNC, non-rigid" of the
family `mutual-visibility`: the opaque robots reach, without colliding, a
configuration in which every robot sees every other one, and stop there
([DiLuna2017Mutual], §7).

**The assumptions of [Bhagat2019Visibility] §II p. 3 and §III pp. 4-9, and
their Lean reading** (hub task 291, ruling of 25 Nov 2026).

* point robots at distinct points (p. 3 "Initially all the robots occupy
  distinct locations"), anonymous, one common algorithm, n not known:
  `body = point`, injective starts, one program for every team (`team =
  any`, n ≥ 2; the n = 1 case is trivial);
* finite state, two internal states, not visible to others (the survey's
  colours column counts the states): `memory = fsta`, access `own`;
* SSYNC, non-rigid moves with an undisclosed minimum travel δ, the unit may
  vary (p. 3 "the unit distance may vary", "The value of δ is not known to
  the robots"): `scheduler = ssync`, `movement = nonRigid 1`,
  `unit = variable` (δ = 1 is a normalisation under the variable unit); no
  chirality: `frames = none`;
* unlimited visibility, opaque robots: `visibility = unlimited`,
  `opacity = opaque`;
* **stronger than the source, algorithm** (review finding 7): the type-1
  move is randomized (p. 6: "ri randomly chooses a line of collinearity from
  Bi(t) and moves along this line", "choose randomly any one of the two
  directions"), and the cycle-breaking step of the proof (p. 9) uses it; the
  model is deterministic (`algorithm = deterministic`), so the row R-Bhagat
  requires a deterministic choice rule the source does not give. The row
  stays STATED; the source-faithful probabilistic reading is the route of
  task #392, not a change of this model;
* termination: the robots terminate when terminal (§III-E p. 6); the round
  runs have no halt (`terminate` is read in the event runs only,
  `Assemble/Plane/Core.lean` ), and the goal
  `visibilityReading = terminating` reads `StoppedFrom` (weak termination,
  finding PE-weak-termination). The upper row is unaffected: a terminal
  robot stays terminal (Lemma 1, p. 9), so a program that idles on terminal
  views is a fixpoint under SSYNC;
* NOT STATED: the one-state lower bound [DiLuna2017Mutual] §7 p. 55
  (reviewed table `RESULT_NOT_STATED` of `scripts/formalize.py` ); the
  colour optimality states its upper half only (`_upper`,
  `COLOUR_TIGHT_UPPER_ONLY`, `TightnessLedger.json` ); both restated after
  engine task #1405;
* time: the rows read finite time only; the time optimality is recorded
  unknown with no declaration; the goal record's `measure := .rounds` is not
  read;
* sanity facts (#291 contract part 4/4, argued): the idle one-state program
  meets the goal on a team of two at distinct points (`StoppedFrom` at round
  0, sight vacuous), and fails on the collinear start (0,0), (1,0), (2,0),
  where the outer robots never see each other.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_fsta_ssync goal_fsta_ssync` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fsta_ssync : Model :=
  Assemble.Plane.Compose.composeT axes_fsta_ssync goal_fsta_ssync parts_fsta_ssync rfl

/-- The team belongs to the instance. -/
theorem model_fsta_ssync_teamAt (u : model_fsta_ssync.Algo) (w : model_fsta_ssync.World) :
    model_fsta_ssync.teamAt u w = model_fsta_ssync.team w := rfl

end MobilityMatters.Survey.MutualVisibility.Models
