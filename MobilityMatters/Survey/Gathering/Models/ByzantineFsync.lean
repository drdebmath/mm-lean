module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `byzantine_fsync` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Byzantine faults, FSYNC" of the family
`gathering`, as the survey records them: `body = point`,
`opacity = transparent`, `scheduler = fsync`, `team = three-plus`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The source fixes `frames = chirality`, which the
survey does **not record** (`PlaneAxes.unrecorded`): [Agmon2006Fault] §2 p.
59: "It is assumed that the direction of the positive y-axis is 90°
counterclockwise of the direction of the positive x-axis". The source fixes
`multiplicity = strong`, which the survey does **not record**
(`PlaneAxes.unrecorded`): [Agmon2006Fault] §2 p. 59: "the result of this step
is a multiset of points P = {p1, . . . , pN}" (and §5: 3-GatherByz with p1 =
p2, p. 78; Lemma 5.4, p. 79). The variant records no `faults`, so the family's
default applies: `faults = byzantine` (`PLANE_DEFAULTS`), fault budget
`f = 1`. A fault-free source needs `faults = none` in the survey data or a
reviewed `PLANE_UNRECORDED_FIXED` axis (engine finding PE-faults-default). -/
def axes_byzantine_fsync : PlaneAxes where
  body := .point
  scheduler := .fsync
  memory := .oblivious
  frames := .chirality
  movement := .nonRigid 1
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .byzantine
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1
  unrecorded := ["frames", "multiplicity"]

/-- The **goal** of the variant "Byzantine faults, FSYNC" of the family
`gathering`: the correct robots meet at one point and remain there; the
correct set is read from the fault witness of the run. -/
def goal_byzantine_fsync : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus
  gatheringKind := .correct

/-- The **meanings of the assumptions** of the variant "Byzantine faults,
FSYNC" of the family `gathering`: one value file per axis of the model and the
goal of the family, read with the variant's goal record (the split of the
engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_byzantine_fsync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_byzantine_fsync

/-- The **model** of the variant "Byzantine faults, FSYNC" of the family
`gathering`: the correct robots meet at one point and remain there; the
correct set is read from the fault witness of the run.

**The model of [Agmon2006Fault] (§2 p. 59; §5, Thms 5.3 and 5.10, pp. 76-81)
and its reading here** (hub task 254).

* FSYNC: `scheduler = fsync`; oblivious, anonymous, deterministic, no light;
* common chirality (p. 59): `frames = chirality`, fixed by the source and
  **not recorded** by the survey;
* a Look returns a multiset (§2 p. 59, §5): `multiplicity = strong`;
* at most f Byzantine robots, the model's budget f = 1
  (`Faults/Byzantine.lean` l. 27-28): the rows read f = 1, Thm 5.3 (n = 3)
  and Thm 5.10 (n ≥ 3f + 1 = 4) together cover every team ≥ 3; Thm 5.10 for
  f ≥ 2 is not a row of this variant (contract shape
  `FaultContracts.byzantineFsyncScope` );
* any start, multiplicity points included: GatherByz is defined on multisets
  (Lemma 5.4, Fig. 19 p. 79), so PE1 (unrestricted starts) is faithful here;
* non-rigid moves of at least S (`movement = non-rigid`, `.nonRigid 1`; with
  the variable unit equivalent to any S by rescaling, #45);
* size (PE2): the model's `size` counts distinct start points; the rows read
  the team;
* the goal: the correct robots gather (`Family/Gathering/Goal.lean`).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_byzantine_fsync goal_byzantine_fsync` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_byzantine_fsync : Model :=
  Assemble.Plane.Compose.composeT axes_byzantine_fsync goal_byzantine_fsync parts_byzantine_fsync rfl

/-- The team belongs to the instance. -/
theorem model_byzantine_fsync_teamAt (u : model_byzantine_fsync.Algo) (w : model_byzantine_fsync.World) :
    model_byzantine_fsync.teamAt u w = model_byzantine_fsync.team w := rfl

/-- The axes of the FSYNC Byzantine gathering variant with a parameterized fault budget. The survey variant's base model uses `f = 1`; results for arbitrary `f` must state their preconditions explicitly. -/
def axes_byzantine_fsync_with_budget (f : ℕ) : PlaneAxes :=
  { axes_byzantine_fsync with faultBudget := f }

/-- The Byzantine FSYNC gathering model with fault budget `f`. -/
noncomputable def model_byzantine_fsync_with_budget (f : ℕ) : Model :=
  Assemble.Plane.Compose.composeT (axes_byzantine_fsync_with_budget f) goal_byzantine_fsync parts_byzantine_fsync rfl

end MobilityMatters.Survey.Gathering.Models
