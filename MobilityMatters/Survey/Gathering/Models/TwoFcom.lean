module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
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
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `two_fcom` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Rendezvous, external light (FCOM), ASYNC,
non-rigid" of the family `gathering`, as the survey records them:
`body = point`, `faults = none`, `memory = fcom`, `opacity = transparent`,
`team = two`, `visibility = unlimited`. The axes the variant does not record
are the defaults of the family. The **unit of distance** of the frames is
`known` (`PlaneUnit`; not an assumption the survey records, routed from the
source): [Flocchini2016Constant] Thm 19: "In non-rigid ASynch, Rendezvous of
two FComm robots with knowledge of δ is solvable with three colors"; §5:
"knowing δ implies also that the robots can agree on a unit distance". A
program may **terminate** (`PlaneAxes.terminate`; routed from the source):
[Flocchini2016Constant] Algorithm 5 lines 18-20: "if dist = 0 then me.state <-
Come; terminate" (Thm 19: "it stays still and waits until Rendezvous is
solved"); `terminate` is the robot stopping for ever, its light visible. -/
def axes_two_fcom : PlaneAxes where
  body := .point
  scheduler := .async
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
  unit := .known
  terminate := true

/-- The **goal** of the variant "Rendezvous, external light (FCOM), ASYNC,
non-rigid" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2). -/
def goal_two_fcom : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .two

/-- The **meanings of the assumptions** of the variant "Rendezvous, external
light (FCOM), ASYNC, non-rigid" of the family `gathering`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_two_fcom : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Fcom.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_two_fcom

/-- The **model** of the variant "Rendezvous, external light (FCOM), ASYNC,
non-rigid" of the family `gathering`: all the robots meet at one point and
stay there ([Suzuki1999Formation], §2).

**Frames of [Flocchini2016Constant] and [Otaka2026TwoState] and their Lean
reading** (hub task 261, ruling of 22 Nov 2026).

Frames: per-round similarities (`frames = none`: the adversary picks
rotation, reflection and origin at every Look; unit `known` ).
[Flocchini2016Constant] §2 p.3-4 and [Otaka2026TwoState] §2 p.4 ("fixed
disorientation", consistent chirality, shared unit) fix each robot's frame
for the whole run. Against Flocchini the per-round adversary is stronger, so
the PROVED Thm 19 row (3 colours) is stronger than the source. Against Otaka
it is stronger too, so the PROVED two-colour impossibility is weaker than
Thm 1, since chirality is not assumed and frames change (plane engine
finding: frames are similarities).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_two_fcom goal_two_fcom` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_two_fcom : Model :=
  Assemble.Plane.Compose.composeT axes_two_fcom goal_two_fcom parts_two_fcom rfl

/-- The team belongs to the instance. -/
theorem model_two_fcom_teamAt (u : model_two_fcom.Algo) (w : model_two_fcom.World) :
    model_two_fcom.teamAt u w = model_two_fcom.team w := rfl

end MobilityMatters.Survey.Gathering.Models
