module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `fat_ssync` of the family `uniform-circle-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Transparent fat robots, SSYNC" of the family
`uniform-circle-formation`, as the survey records them: `body = fat`,
`faults = none`, `frames = one-axis`, `movement = rigid`,
`opacity = transparent`, `scheduler = ssync`, `visibility = unlimited`. The
axes the variant does not record are the defaults of the family. The **unit of
distance** of the frames is `known` (`PlaneUnit`; not an assumption the survey
records, routed from the source): [Mondal2017Uniform] §1.1 p.3: "this radius
can be used as a unit which is common to all robots". -/
def axes_fat_ssync : PlaneAxes where
  body := .fat
  scheduler := .ssync
  memory := .oblivious
  frames := .oneAxis
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .known
  recorded := ["body"]

/-- The **goal** of the variant "Transparent fat robots, SSYNC" of the family
`uniform-circle-formation`: the robots, starting on distinct points, reach the
vertices of a regular n-gon, one robot on each vertex, and stay there
([Flocchini2017Uniform], §2). -/
def goal_fat_ssync : PlaneGoal where
  family := .uniformCircle
  reading := .goal
  measure := .rounds
  team := .threePlus

/-- The **meanings of the assumptions** of the variant "Transparent fat
robots, SSYNC" of the family `uniform-circle-formation`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_fat_ssync : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Fat.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal.meaning goal_fat_ssync

/-- The **model** of the variant "Transparent fat robots, SSYNC" of the family
`uniform-circle-formation`: the robots, starting on distinct points, reach the
vertices of a regular n-gon, one robot on each vertex, and stay there
([Flocchini2017Uniform], §2).

**[Mondal2017Uniform] §1.1 pp.2–3 and Thm 1 p.11 (hub #1482).**

* The robots are "transparent unit discs" and "act as physical
  obstructions". The radius supplies the common unit. Thm 1 asks for
  "without collision" and the cited passages give no contact convention. The
  start and swept separation allow touching.
* Swept separation checks independently chosen positions along each pair of
  moves. It is stronger than a common-progress reading of the synchronized
  cycles.
* The input side length a > 3 is still absent. Thm 1 remains NOT STATED.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_fat_ssync goal_fat_ssync` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_fat_ssync : Model :=
  Assemble.Plane.Compose.composeT axes_fat_ssync goal_fat_ssync parts_fat_ssync rfl (some .touchAllowed)

/-- The team belongs to the instance. -/
theorem model_fat_ssync_teamAt (u : model_fat_ssync.Algo) (w : model_fat_ssync.World) :
    model_fat_ssync.teamAt u w = model_fat_ssync.team w := rfl

end MobilityMatters.Survey.UniformCircleFormation.Models
