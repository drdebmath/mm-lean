module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `limited` of the family `scattering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Scattering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Limited visibility, connectivity preserving"
of the family `scattering`, as the survey records them:
`algorithm = randomized`, `body = point`, `faults = none`,
`opacity = transparent`, `scheduler = ssync`. The axes the variant does not
record are the defaults of the family. -/
def axes_limited : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .limited 1
  opacity := .transparent
  faults := .none
  algorithm := .randomized
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Limited visibility, connectivity preserving"
of the family `scattering`: from a start whose visibility graph (radius 1) is
connected, the robots reach pairwise distinct points and stay there without
ever disconnecting the visibility graph (`ScattersPreservingVisibility`,
[Izumi2018Connectivity]). -/
def goal_limited : PlaneGoal where
  family := .scattering
  reading := .goal
  measure := .rounds
  team := .any
  scatterRadius := some 1

/-- The **meanings of the assumptions** of the variant "Limited visibility,
connectivity preserving" of the family `scattering`: one value file per axis
of the model and the goal of the family, read with the variant's goal record
(the split of the engine by assumption, `scripts/plane_assumption_files.json`,
13 Nov 2026). -/
noncomputable def parts_limited : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited.meaning 1
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Randomized.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal.meaning goal_limited

/-- The **model** of the variant "Limited visibility, connectivity preserving"
of the family `scattering`: from a start whose visibility graph (radius 1) is
connected, the robots reach pairwise distinct points and stay there without
ever disconnecting the visibility graph (`ScattersPreservingVisibility`,
[Izumi2018Connectivity]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_limited goal_limited` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_limited : Model :=
  Assemble.Plane.Compose.composeT axes_limited goal_limited parts_limited rfl

/-- The team belongs to the instance. -/
theorem model_limited_teamAt (u : model_limited.Algo) (w : model_limited.World) :
    model_limited.teamAt u w = model_limited.team w := rfl

end MobilityMatters.Survey.Scattering.Models
