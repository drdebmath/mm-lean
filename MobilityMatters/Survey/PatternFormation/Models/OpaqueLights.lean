module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `opaque_lights` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Opaque robots with lights, ASYNC, one axis,
rigid" of the family `pattern-formation`, as the survey records them:
`body = point`, `faults = none`, `frames = one-axis`, `memory = lights`,
`movement = rigid`, `visibility = unlimited`. The axes the variant does not
record are the defaults of the family. -/
def axes_opaque_lights : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .oneAxis
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Opaque robots with lights, ASYNC, one axis,
rigid" of the family `pattern-formation`: the robots form the pattern of the
instance and keep it ([Suzuki1999Formation], §2). -/
def goal_opaque_lights : PlaneGoal where
  family := .patternFormation
  reading := .terminating
  measure := .rounds
  team := .any
  patternSet := true

/-- The **meanings of the assumptions** of the variant "Opaque robots with
lights, ASYNC, one axis, rigid" of the family `pattern-formation`: one value
file per axis of the model and the goal of the family, read with the variant's
goal record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_opaque_lights : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_opaque_lights

/-- The **model** of the variant "Opaque robots with lights, ASYNC, one axis,
rigid" of the family `pattern-formation`: the robots form the pattern of the
instance and keep it ([Suzuki1999Formation], §2).

**The model of [Bose2021Opaque] (Thms 2 and 7) and its reading here** (hub
task 307).

* point robots, unlimited visibility, **opaque** (a robot hides the robots
  behind it), fault-free, anonymous, ASYNC ([Bose2021Opaque] §3.1, arXiv v4
  pp.6-7);
* local frames: the source's are **persistent** (§3.1 p.6: "for each robot,
  the local coordinate system set by the adversary when it is first
  activated, remains unchanged ... the local coordinate systems of the
  robots are persistent"); the plane engine re-chooses the frame at every
  activation (engine finding PE-frames-per-activation, hub task 1407), so a
  light set in one frame may be read in another: the positive rows of the
  variants with lights state **more** than the source, the impossibility of
  the oblivious variant **less**;
* the goal ([Bose2021Opaque] §3.2 p.7): a final configuration in which no
  robot moves or changes colour, "the lights of all the robots at t are set
  to the same color", similar to P up to "translation, reflection, rotation,
  uniform scaling", and "the movements must be collisionless": read as
  `GoalTerminating` with a set pattern (`patternSet`). `GoalTerminating` has
  **no collision-freedom clause and no uniform-final-colour clause**, so the
  goal is weaker than the source's in these two clauses (follow-up: a
  collision-free, uniform-light terminating goal for point robots, designed
  with hub task 1405);
* the pattern: a set of n points (§3.2 p.7: "for simplicity we assume that P
  has no multiplicities"); the remark "Our algorithms will also work if the
  given pattern P has multiplicities" is not formalised;
* no time measure ("in finite time"): the rows read `Bound.finite`;
* lights with 6 colours, one axis agreed (direction and orientation), rigid
  moves (§3.1 p.6: "the robots are assumed to have Rigid movements");
* rows: Thm 7 (§6 p.25) is a characterisation, solvable "if and only if the
  initial configuration is not symmetric with respect to a line K such that
  1) K is parallel to the agreed axis and 2) K is not passing through any
  robot"; the result row states its sufficiency half on the class
  `¬ MirrorPairedStart` (`ClaimTOn`); the necessity half (Thm 2) is a
  follow-up; the open question is NOT STATED.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_opaque_lights goal_opaque_lights` of the old
-- engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_opaque_lights : Model :=
  Assemble.Plane.Compose.composeT axes_opaque_lights goal_opaque_lights parts_opaque_lights rfl

/-- The team belongs to the instance. -/
theorem model_opaque_lights_teamAt (u : model_opaque_lights.Algo) (w : model_opaque_lights.World) :
    model_opaque_lights.teamAt u w = model_opaque_lights.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
