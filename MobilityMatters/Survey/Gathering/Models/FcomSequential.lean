module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Assemble.Plane.ArbitraryLights.Compose
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `fcom_sequential` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Gathering, external light, sequential
scheduler" of the family `gathering`, as the survey records them:
`body = point`, `faults = none`, `memory = fcom`, `opacity = transparent`,
`scheduler = sequential`, `team = three-plus`, `visibility = unlimited`. The
axes the variant does not record are the defaults of the family. -/
def axes_fcom_sequential : PlaneAxes where
  body := .point
  scheduler := .sequential
  memory := .fcom
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Gathering, external light, sequential
scheduler" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2). -/
def goal_fcom_sequential : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "Gathering, external
light, sequential scheduler" of the family `gathering`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_fcom_sequential : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Sequential.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_fcom_sequential

/-- The **model** of the variant "Gathering, external light, sequential
scheduler" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2).

**The assumptions of [Terai2023Gathering] and their Lean reading** (hub task
257, ruling of 22 Nov 2026).

[Terai2023Gathering] p.4 (e) "Algorithm 7:(2, external, CENT, non-rigid)",
Thm 9 p.34, a self-stabilizing algorithm: arbitrary start colours are the
source's hypothesis (ARBITRARY_LIGHT_VARIANTS, `ArbitraryLights.composeT` ).
CENT is the sequential scheduler (one robot per round, fair); Lemma 8 p.14:
"If CENT is assumed, this algorithm can be implemented without chirality"
(frames = none: per-round similarities, a stronger adversary). Non-rigid
moves (delta = 1).

View: the model's view is local-aware; the PROVED program
(Proofs/FcomSequentialTwo.lean l.568) discards co-located robots, so it is a
local-unaware program as in Terai. The lower bound (one colour = oblivious
robots cannot gather under CENT, Table 2 p.5 citing [5]) is PROVED
(FcomSequentialOneLower.lean l.577, 611).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model
-- `PlaneArbitraryLights.assembleT axes_fcom_sequential goal_fcom_sequential` of
-- the old engine, by `rfl` (`Assemble/Plane/ArbitraryLights/SplitCheck.lean`).
noncomputable def model_fcom_sequential : Model :=
  MobilityMatters.Assemble.PlaneArbitraryLights.Compose.composeT axes_fcom_sequential goal_fcom_sequential parts_fcom_sequential

/-- The variant's sources assume **arbitrary initial colours**, so its model
is composed and definitionally equal to `PlaneArbitraryLights.assembleT` (the
instance carries a colour for every robot). The model with the colours the
program chooses is kept here for the transfers
(`PlaneArbitraryLights.questionOnT_of_old`). -/
-- Composed from the files of the variant's own assumptions; it is the model
-- `assembleT axes_fcom_sequential goal_fcom_sequential` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fcom_sequential_program_lights : Model :=
  Assemble.Plane.Compose.composeT axes_fcom_sequential goal_fcom_sequential parts_fcom_sequential rfl

/-- The team belongs to the instance. -/
theorem model_fcom_sequential_teamAt (u : model_fcom_sequential.Algo) (w : model_fcom_sequential.World) :
    model_fcom_sequential.teamAt u w = model_fcom_sequential.team w := rfl

end MobilityMatters.Survey.Gathering.Models
