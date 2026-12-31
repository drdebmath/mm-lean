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
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `opaque_oblivious_compass` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Opaque oblivious robots, ASYNC, compass" of
the family `pattern-formation`, as the survey records them: `body = point`,
`faults = none`, `frames = compass`, `visibility = unlimited`. The axes the
variant does not record are the defaults of the family. -/
def axes_opaque_oblivious_compass : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .compass
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Opaque oblivious robots, ASYNC, compass" of
the family `pattern-formation`: the robots form the pattern of the instance
and keep it ([Suzuki1999Formation], §2). -/
def goal_opaque_oblivious_compass : PlaneGoal where
  family := .patternFormation
  reading := .terminating
  measure := .rounds
  team := .any
  patternSet := true

/-- The **meanings of the assumptions** of the variant "Opaque oblivious
robots, ASYNC, compass" of the family `pattern-formation`: one value file per
axis of the model and the goal of the family, read with the variant's goal
record (the split of the engine by assumption,
`scripts/plane_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_opaque_oblivious_compass : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_opaque_oblivious_compass

/-- The **model** of the variant "Opaque oblivious robots, ASYNC, compass" of
the family `pattern-formation`: the robots form the pattern of the instance
and keep it ([Suzuki1999Formation], §2).

**The model of [Bose2021Opaque] (Thm 1) and its reading here** (hub task
307).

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
* oblivious robots (no light), both axes agreed; the source's moves are
  rigid (§3.1 p.6), the survey records none, so the model reads the family
  default `.nonRigid 1` until the survey-data correction `movement = rigid`
  (rigid gives the stronger impossibility);
* rows: Thm 1 (§4 p.7) with n = 3k+2, k > 1 robots: the team class
  `8 ≤ n ∧ n % 3 = 2`; `QuestionT` (= ¬ClaimT) is weaker than Thm 1, which
  gives an unsolvable instance for each such n.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model
-- `assembleT axes_opaque_oblivious_compass goal_opaque_oblivious_compass` of the
-- old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_opaque_oblivious_compass : Model :=
  Assemble.Plane.Compose.composeT axes_opaque_oblivious_compass goal_opaque_oblivious_compass parts_opaque_oblivious_compass rfl

/-- The team belongs to the instance. -/
theorem model_opaque_oblivious_compass_teamAt (u : model_opaque_oblivious_compass.Algo) (w : model_opaque_oblivious_compass.World) :
    model_opaque_oblivious_compass.teamAt u w = model_opaque_oblivious_compass.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
