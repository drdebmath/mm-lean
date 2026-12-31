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
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `two_fsta` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Rendezvous, internal light (FSTA), SSYNC,
non-rigid" of the family `gathering`, as the survey records them:
`body = point`, `faults = none`, `memory = fsta`, `opacity = transparent`,
`scheduler = ssync`, `team = two`, `visibility = unlimited`. The axes the
variant does not record are the defaults of the family. The **unit of
distance** of the frames is `known` (`PlaneUnit`; not an assumption the survey
records, routed from the source): [Flocchini2016Constant] Thm 18: "In
non-rigid SSynch, Rendezvous of two FState robots with knowledge of δ is
solvable with three colors"; §5: "knowing δ implies also that the robots can
agree on a unit distance". -/
def axes_two_fsta : PlaneAxes where
  body := .point
  scheduler := .ssync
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
  unit := .known

/-- The **goal** of the variant "Rendezvous, internal light (FSTA), SSYNC,
non-rigid" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2). -/
def goal_two_fsta : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant "Rendezvous, internal
light (FSTA), SSYNC, non-rigid" of the family `gathering`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_two_fsta : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fsta.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_fsta

/-- The **model** of the variant "Rendezvous, internal light (FSTA), SSYNC,
non-rigid" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2).

**The assumptions of [Flocchini2016Constant] and [Otaka2026TwoState] and
their Lean reading** (hub task 262, ruling of 22 Nov 2026).

[Flocchini2016Constant] Thm 18 p.13: "In non-rigid SSynch, Rendezvous of two
FState robots with knowledge of δ is solvable with three colors"; the proof:
"Both robots start in state A" (Algorithm 4 p.14). Lean reading: SSYNC,
`.nonRigid 1` with unit `known` (δ = 1 globally), the light the program
chooses at the start (preset). Algorithm 4's `terminate` at distance 0 is
read as staying for ever. FAITHFUL; the row
`obligation_Flocchini2016Constant_two_fsta_0` (Claims/Gathering/TwoFsta.lean
l.29) is PROVED
(`FstaDeltaKnown.obligation_Flocchini2016Constant_two_fsta_0_discharged`),
and the colours optimality (l.48) by
`obligation_optimal_colours_two_fsta_discharged`.

Lower bound: [Otaka2026TwoState] Thm 1 p.7 (SSYNC, rigid, consistent
chirality, shared unit). The row (l.44) is PROVED
(`TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fsta_0_discharged`) and
WEAKER than Thm 1: no chirality, frames change, non-rigid; the survey
precondition "holds even with rigid moves, chirality and a common unit" is
not stated.

Frames: per-round similarities of scale 1 (`frames = none`, unit `known` ).
[Flocchini2016Constant] §2 and [Otaka2026TwoState] §2 p.4 fix each robot's
frame, so the PROVED Thm 18 row is stronger and the PROVED Otaka
impossibility weaker than the sources (plane engine finding: frames are
similarities).

Open question (l.58, text only): rendezvous when δ is unknown
([Flocchini2016Constant] §6 p.16). It is a different model (δ is known
here), so it is NOT STATED. Under the variable unit no FSTA program solves
(`TwoRobotNormalised`, `own_colour_fails` ), so the open case is δ unknown
with each robot's own fixed unit. Time is not analysed (time optimality
`unknown`, no declaration).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_two_fsta goal_two_fsta` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_fsta : Model :=
  Assemble.Plane.Compose.composeT axes_two_fsta goal_two_fsta parts_two_fsta rfl

/-- The team belongs to the instance. -/
theorem model_two_fsta_teamAt (u : model_two_fsta.Algo) (w : model_two_fsta.World) :
    model_two_fsta.teamAt u w = model_two_fsta.team w := rfl

end MobilityMatters.Survey.Gathering.Models
