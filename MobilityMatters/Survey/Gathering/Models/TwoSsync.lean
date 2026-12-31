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
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `two_ssync` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Two robots, SSYNC" of the family `gathering`,
as the survey records them: `body = point`, `faults = none`,
`opacity = transparent`, `scheduler = ssync`, `team = two`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_two_ssync : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Two robots, SSYNC" of the family `gathering`:
all the robots meet at one point and stay there ([Suzuki1999Formation], §2).
-/
def goal_two_ssync : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant "Two robots, SSYNC" of
the family `gathering`: one value file per axis of the model and the goal of
the family, read with the variant's goal record (the split of the engine by
assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_two_ssync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_ssync

/-- The **model** of the variant "Two robots, SSYNC" of the family
`gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2).

**The assumptions of [Flocchini2016Constant] and [Suzuki1999Formation] and
their Lean reading** (hub task 264, ruling of 22 Nov 2026).

[Suzuki1999Formation] §2 p.1351 and [Flocchini2016Constant] §2 p.3-4: two
anonymous oblivious point robots, own coordinate systems and units, SSYNC
with a fair scheduler (IsSSync, Common/Schedule.lean:29-30); Suzuki also
assumes chirality, fixed frames and rigid moves, Flocchini does not.

Lean reading: frames are all similarities, drawn by the adversary each round
(frames = none), and moves are non-rigid with delta = 1. The adversary is at
least as strong as both sources', so the PROVED impossibility
(Proofs.lean:481-508) is the survey's 'without additional assumptions' form,
weaker than Suzuki Thm 3.1 p.1353 (engine finding: frames are similarities).

Start: size = distinct start points (PE2); the row's size = 2 is Suzuki's
distinct-start hypothesis; co-located starts are admitted (PE1) and solved
trivially (two_ssync_goal_met).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_two_ssync goal_two_ssync` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_ssync : Model :=
  Assemble.Plane.Compose.composeT axes_two_ssync goal_two_ssync parts_two_ssync rfl

/-- The team belongs to the instance. -/
theorem model_two_ssync_teamAt (u : model_two_ssync.Algo) (w : model_two_ssync.World) :
    model_two_ssync.teamAt u w = model_two_ssync.team w := rfl

end MobilityMatters.Survey.Gathering.Models
