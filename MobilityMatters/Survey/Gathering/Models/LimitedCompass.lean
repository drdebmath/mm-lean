module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `limited_compass` of the family `gathering`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Limited visibility with a compass, ASYNC" of
the family `gathering`, as the survey records them: `body = point`,
`faults = none`, `frames = compass`, `opacity = transparent`. The axes the
variant does not record are the defaults of the family. The **unit of
distance** of the frames is `known` (`PlaneUnit`; not an assumption the survey
records, routed from the source): [Flocchini2005Limited] p.156
Diagonal_Movement reads V; V common, so units of V are a common unit (p.149
fn.1). -/
def axes_limited_compass : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .compass
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .limited 1
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  connectedGatheringStart := true
  unit := .known

/-- The **goal** of the variant "Limited visibility with a compass, ASYNC" of
the family `gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2). -/
def goal_limited_compass : PlaneGoal where
  family := .gathering
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "Limited visibility
with a compass, ASYNC" of the family `gathering`: one value file per axis of
the model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_limited_compass : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited.meaning 1
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_limited_compass

/-- The **model** of the variant "Limited visibility with a compass, ASYNC" of
the family `gathering`: all the robots meet at one point and stay there
([Suzuki1999Formation], §2).

**The assumptions of [Flocchini2005Limited] and their Lean reading** (hub
task 260, ruling of 22 Nov 2026).

[Flocchini2005Limited] Thm 4.2 (PDF p.20): ASYNC oblivious anonymous robots,
limited visibility V, no multiplicity detection, agreement on the directions
and orientations of both axes (not on unit or origin), from a start whose
distance graph (edges at distance <= V) is connected. Lean: async event
runs, `.oblivious`, frames = compass, `.nonRigid 1`, visibility `.limited 1`
(V = 1 in the common visibility unit), multiplicity none,
`connectedGatheringStart := true` (PLANE_GATHERING_CONNECTED_STARTS).

The lower-bound row (Lemma 4.7, PDF pp.12-13: a disconnected start, FSYNC,
every view empty) is discharged over the sibling model
`Proofs.model_disconnected_compass` (`connectedGatheringStart := false`,
same assumption list; Proofs.lean l.231, l.275), not over this model, where
it would contradict the result row. The result row and the colour optimality
are STATED ONLY (no connected-start solver).

Non-rigidity vacuous: every move of the algorithm has length <= V (Lemma 4.1
p.157).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_limited_compass goal_limited_compass` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_limited_compass : Model :=
  Assemble.Plane.Compose.composeT axes_limited_compass goal_limited_compass parts_limited_compass rfl

/-- The team belongs to the instance. -/
theorem model_limited_compass_teamAt (u : model_limited_compass.Algo) (w : model_limited_compass.World) :
    model_limited_compass.teamAt u w = model_limited_compass.team w := rfl

end MobilityMatters.Survey.Gathering.Models
