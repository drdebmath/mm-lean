module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `byzantine_ssync` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Byzantine faults, SSYNC" of the family
`gathering`, as the survey records them: `body = point`,
`opacity = transparent`, `scheduler = ssync`, `team = three-plus`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The variant records no `faults`, so the family's
default applies: `faults = byzantine` (`PLANE_DEFAULTS`), fault budget
`f = 1`. A fault-free source needs `faults = none` in the survey data or a
reviewed `PLANE_UNRECORDED_FIXED` axis (engine finding PE-faults-default). -/
def axes_byzantine_ssync : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .byzantine
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1

/-- The **goal** of the variant "Byzantine faults, SSYNC" of the family
`gathering`: the correct robots meet at one point and remain there; the
correct set is read from the fault witness of the run. -/
def goal_byzantine_ssync : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus
  gatheringKind := .correct

/-- The **meanings of the assumptions** of the variant "Byzantine faults,
SSYNC" of the family `gathering`: one value file per axis of the model and the
goal of the family, read with the variant's goal record (the split of the
engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_byzantine_ssync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Byzantine.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_byzantine_ssync

/-- The **model** of the variant "Byzantine faults, SSYNC" of the family
`gathering`: the correct robots meet at one point and remain there; the
correct set is read from the fault witness of the run.

**The assumptions of [Agmon2006Fault] and their Lean reading** (hub task
254, ruling of 19 Nov 2026): p. 56 (abstract, "asynchronous"), p. 59, Thm
4.4 and its proof pp. 73-74.

SSYNC, Byzantine f = 1, `frames = none`, `multiplicity = none`, team exactly
3 for the impossibility row. Agmon's robots are stronger (common chirality,
multiset Looks), so an impossibility for them implies the model's row for
weaker robots: the row is implied by the source, weaker than its stronger
form ("holds even with common chirality and multiplicity detection", not
stated).

Movement: the proof of Thm 4.4 lets the adversary stop robots after a small
distance S; with `.nonRigid 1` the transfer relies on rescaling the start
under the variable unit (argued, #45). Start (PE1) only helps the adversary.
Size (PE2): rows read the team.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_byzantine_ssync goal_byzantine_ssync` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_byzantine_ssync : Model :=
  Assemble.Plane.Compose.composeT axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync rfl

/-- The team belongs to the instance. -/
theorem model_byzantine_ssync_teamAt (u : model_byzantine_ssync.Algo) (w : model_byzantine_ssync.World) :
    model_byzantine_ssync.teamAt u w = model_byzantine_ssync.team w := rfl

end MobilityMatters.Survey.Gathering.Models
