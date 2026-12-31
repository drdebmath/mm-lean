module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `opaque_lights_fsync` of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Opaque robots with lights, FSYNC" of the
family `uniform-circle-formation`, as the survey records them: `body = point`,
`faults = none`, `memory = lights`, `movement = rigid`, `scheduler = fsync`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_opaque_lights_fsync : PlaneAxes where
  body := .point
  scheduler := .fsync
  memory := .lights
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Opaque robots with lights, FSYNC" of the
family `uniform-circle-formation`: the robots, starting on distinct points,
reach the vertices of a regular n-gon, one robot on each vertex, and stay
there ([Flocchini2017Uniform], §2). -/
def goal_opaque_lights_fsync : PlaneGoal where
  family := .uniformCircle
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "Opaque robots with
lights, FSYNC" of the family `uniform-circle-formation`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_opaque_lights_fsync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Fsync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal.meaning goal_opaque_lights_fsync

/-- The **model** of the variant "Opaque robots with lights, FSYNC" of the
family `uniform-circle-formation`: the robots, starting on distinct points,
reach the vertices of a regular n-gon, one robot on each vertex, and stay
there ([Flocchini2017Uniform], §2).

**Source audit (hub task 322, ruling of 23 Nov 2026).** [Feletti2018Opaque]
(sect. 2, p.4) and [Feletti2023Schedulers] (sect. 2.4, p.4): point robots;
opaque; luminous (O(1) colours, initially off); anonymous; completely
disoriented (`frames = none`, unit variable); n unknown (one team-free
program); rigid moves; FSYNC (one epoch is one round); distinct starts; time
in rounds.

* D1 (plane engine finding, ruling of 23 Nov 2026): the papers fix one local
  frame per robot for the whole run ([Feletti2023Schedulers] sect. 2.4, p.4:
  "its own local coordinate system, unit distance, and chirality";
  [Feletti2018Opaque] p.4; [Feletti2023Log] p.3); here the adversary may
  re-choose every robot's frame, handedness included, at every activation
  (`Parts.framesOkRun`, `Assemble/Plane/Compose.lean` ). The upper rows
  therefore state more than the papers: a proof must not use a robot's own
  chirality across cycles;
* D2: the theorems also avoid collisions ([Feletti2018Opaque] p.2); the goal
  does not ask for it, so the rows are weaker there;
* D3: the rows read team >= 3 (`team := .threePlus`).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_opaque_lights_fsync goal_opaque_lights_fsync` of
-- the old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_opaque_lights_fsync : Model :=
  Assemble.Plane.Compose.composeT axes_opaque_lights_fsync goal_opaque_lights_fsync parts_opaque_lights_fsync rfl

/-- The team belongs to the instance. -/
theorem model_opaque_lights_fsync_teamAt (u : model_opaque_lights_fsync.Algo) (w : model_opaque_lights_fsync.World) :
    model_opaque_lights_fsync.teamAt u w = model_opaque_lights_fsync.team w := rfl

end MobilityMatters.Survey.UniformCircleFormation.Models
