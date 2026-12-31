module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta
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
# The model of the variant `two_fsta_async` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Rendezvous, internal light (FSTA), ASYNC" of
the family `gathering`, as the survey records them: `body = point`,
`faults = none`, `memory = fsta`, `opacity = transparent`, `team = two`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The **unit of distance** of the frames is `fixed`
(`PlaneUnit`; not an assumption the survey records, routed from the source):
[Flocchini2016Constant] §6: "it must be determined whether or not it is
possible for FState robots to rendezvous in ASynch" (robots with their own
unit distance, §2); [Masuzawa2026Disorientation] Table 2 (VD+FUD): ASYNC FSTA
"3-?"; under VD it is impossible already in SSYNC (Thm 1(i)). -/
def axes_two_fsta_async : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .fsta
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .fixed

/-- The **goal** of the variant "Rendezvous, internal light (FSTA), ASYNC" of
the family `gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2). -/
def goal_two_fsta_async : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant "Rendezvous, internal
light (FSTA), ASYNC" of the family `gathering`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_two_fsta_async : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_fsta_async

/-- The **model** of the variant "Rendezvous, internal light (FSTA), ASYNC" of
the family `gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2).

**The assumptions of [Otaka2026TwoState], [Flocchini2016Constant] and
[Masuzawa2026Disorientation] and their Lean reading** (hub task 262, ruling
of 22 Nov 2026).

ASYNC: event runs (`atomicAsync = false`), `.nonRigid 1` with δ unknown to
the robots, frames per-round similarities with a fixed unit (`frames =
none`, unit `fixed` ): [Masuzawa2026Disorientation] VD+FUD (§2). The light
is the one the program chooses at the start (preset).

Lower bound: [Otaka2026TwoState] Thm 1 p.7 (SSYNC, rigid, consistent
chirality, shared unit, fixed frames), "hence also in ASYNC". The row
`obligation_lb_Otaka2026TwoState_two_fsta_async_0`
(Claims/Gathering/TwoFstaAsync.lean l.39) is PROVED (NON-VACUITY PENDING)
over the event model
(`TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fsta_async_0_discharged`);
there is no `Met` theorem for this variant. It is WEAKER than Thm 1: no
chirality, frames change, non-rigid.

Open question (l.53): "it must be determined whether or not it is possible
for FState robots to rendezvous in ASynch" ([Flocchini2016Constant] §6
p.16); [Masuzawa2026Disorientation] Table 2 (VD+FUD, ASYNC FSTA "3-?").
Stated (`OPEN_STATED` of `scripts/formalize.py` ) as
`ClaimT M Bound.finite Bound.finite Bound.finite Bound.finite`: some FSTA
program with finitely many colours gathers from every admitted start.
Non-rigid moves and per-round frames make the Lean question at least as hard
as the sources'. Colours and time optimality are open (no declaration).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_two_fsta_async goal_two_fsta_async` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_fsta_async : Model :=
  Assemble.Plane.Compose.composeT axes_two_fsta_async goal_two_fsta_async parts_two_fsta_async rfl

/-- The team belongs to the instance. -/
theorem model_two_fsta_async_teamAt (u : model_two_fsta_async.Algo) (w : model_two_fsta_async.World) :
    model_two_fsta_async.teamAt u w = model_two_fsta_async.team w := rfl

end MobilityMatters.Survey.Gathering.Models
