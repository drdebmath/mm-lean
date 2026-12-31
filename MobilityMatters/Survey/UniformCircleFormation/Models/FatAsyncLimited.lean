module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `fat_async_limited` of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Opaque fat robots, ASYNC, limited visibility,
compass" of the family `uniform-circle-formation`, as the survey records them:
`body = fat`, `faults = none`, `frames = compass`, `movement = rigid`. The
axes the variant does not record are the defaults of the family. The **unit of
distance** of the frames is `known` (`PlaneUnit`; not an assumption the survey
records, routed from the source): [Mondal2020Uniform] §4.1 p.16: "common unit
distance". -/
def axes_fat_async_limited : PlaneAxes where
  body := .fat
  scheduler := .async
  memory := .oblivious
  frames := .compass
  movement := .rigid
  multiplicity := .none
  visibility := .limited 1
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .known
  recorded := ["body"]

/-- The **goal** of the variant "Opaque fat robots, ASYNC, limited visibility,
compass" of the family `uniform-circle-formation`: the robots, starting on
distinct points, reach the vertices of a regular n-gon, one robot on each
vertex, and stay there ([Flocchini2017Uniform], §2). -/
def goal_fat_async_limited : PlaneGoal where
  family := .uniformCircle
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "Opaque fat robots,
ASYNC, limited visibility, compass" of the family `uniform-circle-formation`:
one value file per axis of the model and the goal of the family, read with the
variant's goal record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_fat_async_limited : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited.meaning 1
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal.meaning goal_fat_async_limited

/-- The **model** of the variant "Opaque fat robots, ASYNC, limited
visibility, compass" of the family `uniform-circle-formation`: the robots,
starting on distinct points, reach the vertices of a regular n-gon, one robot
on each vertex, and stay there ([Flocchini2017Uniform], §2).

**[Mondal2020Uniform] §4.1 p.16, Defs. 3–4 (hub #1482).**

* Robots move rigidly and asynchronously, are "non-transparent, i.e.,
  opaque", and have a "common unit distance". The range Rv is equal for all
  robots. Each instance fixes a range in radius units and one program runs
  at all admitted ranges.
* Look uses the closed centre-distance filter with centre sight. Each world
  supplies Rv in the subtype 2 < Rv; the world supplies the range to every
  Look of the run. Ranges Rv ≤ 2 are NOT FORMALISED.
* The start and swept separation allow touching. The common origin and given
  circle centre and radius are still absent. Thm 1 remains NOT STATED.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_fat_async_limited goal_fat_async_limited` of the
-- old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fat_async_limited : Model :=
  MobilityMatters.Assemble.Plane.Compose.composeRangeT axes_fat_async_limited goal_fat_async_limited parts_fat_async_limited MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited.meaning (some .touchAllowed)

/-- The team belongs to the instance. -/
theorem model_fat_async_limited_teamAt (u : model_fat_async_limited.Algo) (w : model_fat_async_limited.World) :
    model_fat_async_limited.teamAt u w = model_fat_async_limited.team w := rfl

end MobilityMatters.Survey.UniformCircleFormation.Models
