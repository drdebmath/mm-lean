module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `compass` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "ASYNC with a common compass" of the family
`pattern-formation`, as the survey records them: `body = point`,
`faults = none`, `frames = compass`, `opacity = transparent`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_compass : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .compass
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "ASYNC with a common compass" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2). -/
def goal_compass : PlaneGoal where
  family := .patternFormation
  reading := .terminating
  measure := .rounds
  team := .any
  patternSet := true

/-- The **meanings of the assumptions** of the variant "ASYNC with a common
compass" of the family `pattern-formation`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_compass : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_compass

/-- The **model** of the variant "ASYNC with a common compass" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2).

**The model of [Flocchini2008Arbitrary] (Thm 4.1) and its reading here**
(hub task 306).

* point robots, unlimited visibility, anonymous, oblivious, deterministic,
  ASYNC (CORDA), no multiplicity detection, distinct start positions (§2,
  TCS 407 pp.414-416);
* non-rigid moves with a minimum distance δ > 0 (§2, A2): `.nonRigid 1`, a
  specialisation (Algorithm Complete works for every δ);
* total agreement on the directions and orientations of both axes, but "this
  does not imply agreement on the origin and the unit of distance" (§4
  p.420): `compassFrames`, the unit `variable`;
* local frames are re-chosen by the engine at every activation (engine
  finding PE-frames-per-activation, hub task 1407); the source does not
  state that they persist (hub task 305 F6 wording); the robots are
  oblivious, so a re-chosen frame acts like a fresh robot;
* the goal (§2.3 p.416): a final configuration similar to the set P,
  "translated, rotated, scaled, and flipped into its mirror position", "in a
  finite number of cycles"; Algorithm Complete ends with "STOP":
  `GoalTerminating`, `patternSet`. Thm 4.1 (p.421) also says "while avoiding
  collisions": `GoalTerminating` has **no collision-freedom clause**, so the
  goal is weaker in that clause (follow-up with the point-robot
  collision-free goal, hub tasks 307 C5 and 1405);
* time "in a finite number of cycles": `Bound.finite`.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_compass goal_compass` of the old engine, by `rfl`
-- (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_compass : Model :=
  Assemble.Plane.Compose.composeT axes_compass goal_compass parts_compass rfl

/-- The team belongs to the instance. -/
theorem model_compass_teamAt (u : model_compass.Algo) (w : model_compass.World) :
    model_compass.teamAt u w = model_compass.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
