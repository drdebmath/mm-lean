module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `crash` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Crash faults, SSYNC" of the family
`gathering`, as the survey records them: `body = point`, `faults = crash`,
`multiplicity = weak`, `opacity = transparent`, `scheduler = ssync`,
`team = three-plus`, `visibility = unlimited`. The axes the variant does not
record are the defaults of the family. -/
def axes_crash : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .weak
  visibility := .unlimited
  opacity := .transparent
  faults := .crash
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1
  crashAllButOne := true

/-- The **goal** of the variant "Crash faults, SSYNC" of the family
`gathering`: the correct robots meet at one point and remain there; the
correct set is read from the fault witness of the run. -/
def goal_crash : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus
  gatheringKind := .correct

/-- The **meanings of the assumptions** of the variant "Crash faults, SSYNC"
of the family `gathering`: one value file per axis of the model and the goal
of the family, read with the variant's goal record (the split of the engine by
assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_crash : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_crash

/-- The **model** of the variant "Crash faults, SSYNC" of the family
`gathering`: the correct robots meet at one point and remain there; the
correct set is read from the fault witness of the run.

**The model of [Pattanayak2019Crash] (Sec. 2 p. 2, Problem 1 and Theorem 1
p. 3, Theorem 2 p. 5) and its reading here** (hub task 255).

* point robots with unlimited visibility that do not hide each other:
  `body = point`, `visibility = unlimited`, `opacity = transparent`;
* oblivious, anonymous, deterministic, no light: `memory = oblivious`,
  `ids = anonymous`, `algorithm = deterministic`;
* SSYNC (Problem 1): `scheduler = ssync`;
* "no agreement in coordinate system" (Problem 1): `frames = none`, every
  similarity of the plane, reflections included, so no chirality;
  [Agmon2006Fault] §3.3 (pp. 14-15) has no common orientation either;
* weak multiplicity detection (Problem 1, Theorem 1): `multiplicity = weak`;
  [Agmon2006Fault]'s Gathercrash also tests only for a multiplicity point;
* a move covers at least a fixed distance S (Behavior 1, p. 3):
  `movement = non-rigid`, `.nonRigid 1`, with the variable unit equivalent
  to any S by rescaling;
* crashes at any time, at most n - 1 robots ((n, n - 1) crash system,
  Problem 1): `faults = crash` with `crashAllButOne`, the budget k - 1
  (`Faults.lean` l. 45); a crashed robot stays visible and looks like a
  correct one;
* n ≥ 3 robots: `team = three-plus`;
* starts: every configuration, co-located robots included; the model has no
  start class. The source's legal starts (at most one multiplicity point,
  Sec. 2 p. 2) are a class of the rows (`INSTANCE_CLASS`,
  `FaultContracts.legalCrashStart` ), not of the model: the lower bound of
  Theorem 1 is stated on the non-legal starts of the same model
  (`CrashMultiplicityImpossible.nonLegalStart`);
* the goal: the correct robots meet at one point and remain there
  (`Family/Gathering/Goal.lean`, `gatheringKind = correct` );
* not in this model: the strong multiplicity detection of [Bouzid2013Crash]
  and [Bramas2015WaitFree] and the chirality of [Bouzid2013Crash] (their
  rows are not stated); the budget f = 1 of [Agmon2006Fault] Theorem 3.8
  (its row is not stated; the legal-start row of [Pattanayak2019Crash]
  subsumes it).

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

end MobilityMatters.Survey.Gathering.Models
