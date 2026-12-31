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
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Homonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `homonymous` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Homonymous robots, SSYNC" of the family
`gathering`, as the survey records them: `body = point`, `faults = none`,
`ids = homonymous`, `opacity = transparent`, `scheduler = ssync`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_homonymous : PlaneAxes where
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
  ids := .homonymous 1
  faultBudget := 0

/-- The **goal** of the variant "Homonymous robots, SSYNC" of the family
`gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2). -/
def goal_homonymous : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "Homonymous robots,
SSYNC" of the family `gathering`: one value file per axis of the model and the
goal of the family, read with the variant's goal record (the split of the
engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_homonymous : Assemble.Plane.Compose.Parts where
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
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Homonymous.meaning 1
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_homonymous

/-- The **model** of the variant "Homonymous robots, SSYNC" of the family
`gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2).

**The assumptions of [Asahiro2025MAS] and their Lean reading** (hub task
258, ruling of 22 Nov 2026).

* identifiers: `ids = homonymous 1`, but the plane engine never reads `ids`
  (`HomonymousScope.engine_ignores_ids`), so the model is the anonymous one;
  the result row (2 identifiers) and the colour optimality are NOT STATED;
* view: Asahiro §1 p.1, a robot "identifies the multiset of the robots'
  positions" (strong multiplicity); here `multiplicity = none`, so the
  PROVED anonymous impossibility (Proofs.lean l.557) is WEAKER than the
  source's (robots see less);
* the crash precondition of the lower bound (one crash, any number of
  identifiers) is NOT STATED: the variant has no faults and no goal that
  gathers the crashed robot.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_homonymous goal_homonymous` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_homonymous : Model :=
  Assemble.Plane.Compose.composeT axes_homonymous goal_homonymous parts_homonymous rfl

/-- The team belongs to the instance. -/
theorem model_homonymous_teamAt (u : model_homonymous.Algo) (w : model_homonymous.World) :
    model_homonymous.teamAt u w = model_homonymous.team w := rfl

end MobilityMatters.Survey.Gathering.Models
