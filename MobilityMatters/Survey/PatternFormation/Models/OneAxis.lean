module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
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
# The model of the variant `one_axis` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "ASYNC with one common axis" of the family
`pattern-formation`, as the survey records them: `body = point`,
`faults = none`, `frames = one-axis`, `opacity = transparent`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_one_axis : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .oneAxis
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "ASYNC with one common axis" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2). -/
def goal_one_axis : PlaneGoal where
  family := .patternFormation
  reading := .terminating
  measure := .rounds
  team := .any
  patternSet := true

/-- The **meanings of the assumptions** of the variant "ASYNC with one common
axis" of the family `pattern-formation`: one value file per axis of the model
and the goal of the family, read with the variant's goal record (the split of
the engine by assumption, `scripts/plane_assumption_files.json`, 13 Nov 2026).
-/
noncomputable def parts_one_axis : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_one_axis

/-- The **model** of the variant "ASYNC with one common axis" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2).

**The model of [Flocchini2008Arbitrary] (Thm 5.1, Result 2; Cor 2.1) and its
reading here** (hub task 307).

* point robots, unlimited visibility, anonymous, oblivious, ASYNC (CORDA),
  non-rigid moves with a minimum distance δ > 0 (§2, TCS 407 pp.414-416):
  `.nonRigid 1`, the same under scaling since the admitted instances are
  closed under scaling;
* one axis agreed, the direction and orientation of North (§2.2):
  `oneAxisFrames`;
* local frames: "Each robot has its own, local view ... a local Cartesian
  coordinate system" (§2); the source does not say whether frames persist;
  the engine re-chooses them at every activation, which the source does not
  state (engine finding PE-frames-per-activation); the robots are oblivious,
  so a re-chosen frame acts like a fresh robot;
* the pattern is a set of points (§2.3) and the goal a final configuration
  similar to it "in a finite number of cycles", reflections allowed:
  `GoalTerminating`, `patternSet`;
* rows: Thm 5.1 for odd n as `ClaimT` with the team class
  `atLeast (if Even n then n+1 else 0)`; the colour optimality is its upper
  half, its lower half vacuous at 0 colours; the impossibility for even n
  (Cor 2.1) is restated on its class by hub task 46.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_one_axis goal_one_axis` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_one_axis : Model :=
  Assemble.Plane.Compose.composeT axes_one_axis goal_one_axis parts_one_axis rfl

/-- The team belongs to the instance. -/
theorem model_one_axis_teamAt (u : model_one_axis.Algo) (w : model_one_axis.World) :
    model_one_axis.teamAt u w = model_one_axis.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
