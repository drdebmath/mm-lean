module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniversalPatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `sequential` of the family `universal-pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniversalPatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "Sequential schedulers" of the family
`universal-pattern-formation`, as the survey records them: `body = point`,
`faults = none`, `opacity = transparent`, `scheduler = sequential`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. -/
def axes_sequential : PlaneAxes where
  body := .point
  scheduler := .sequential
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal** of the variant "Sequential schedulers" of the family
`universal-pattern-formation`: from any start, the robots form the set pattern
of the instance, of 2 to n points (the set of occupied points is similar to
it), and stop ([Flocchini2026Universal], §2.3, UPF*). -/
def goal_sequential : PlaneGoal where
  family := .universalPatternFormation
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "Sequential schedulers"
of the family `universal-pattern-formation`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_sequential : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Sequential.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.UniversalPatternFormation.Goal.meaning goal_sequential

/-- The **model** of the variant "Sequential schedulers" of the family
`universal-pattern-formation`: from any start, the robots form the set pattern
of the instance, of 2 to n points (the set of occupied points is similar to
it), and stop ([Flocchini2026Universal], §2.3, UPF*).

**The model of [Flocchini2026Universal] (§2.1-2.3, pp. 4-5; §4, p. 11;
Theorems 2-3, pp. 17, 20) and its reading here** (hub task 716).

* the problem UPF* (§2.3, p. 5): a pattern is a set of 2 to n distinct
  points, formed when the set Q(t) of occupied points is similar to it, and
  the robots no longer move: the goal
  `Survey.UniversalPatternFormation.InstanceGoalUPFStar`, read by
  `Family/UniversalPatternFormation/Goal.lean`; the instance's pattern has
  no repeated point and between 2 and n points (the single point is
  gathering, which needs weak multiplicity detection, Theorem 4, p. 20);
* any start, several robots possibly on one point (abstract, p. 1): the
  start condition asks nothing of the start configuration;
* sequential scheduler, one robot active at a time, every robot activated
  infinitely often (§2.2, p. 4): `scheduler = sequential`; time is counted
  in epochs (§2.2, p. 4), the model's measure in rounds of the schedule;
* oblivious robots without lights (§2.1, p. 4): `memory = oblivious`, no
  colour;
* no agreement on coordinate systems nor on chirality (§2.1, p. 4):
  `frames = none`, the unit variable;
* non-rigid moves, a move covers at least a distance delta > 0 unknown to
  the robots (§2.1, p. 4): `movement = non-rigid` (`.nonRigid 1`, with the
  unit of the robots' variable frames);
* no multiplicity detection of any kind (§2.1, p. 4; §4, p. 11):
  `multiplicity = none`;
* anonymous, deterministic, point robots with unlimited visibility,
  transparent: `ids = anonymous`, `algorithm = deterministic`,
  `body = point`, `visibility = unlimited`, `opacity = transparent`;
* no faults: `faults = none`;
* the number n >= 2 of robots unknown to the robots ("|R| is unknown", §4,
  p. 11): one program uniform across teams (`team = any`, so n >= 2).

Every assumption of the source is expressed; none is marked not expressible.

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions
-- (`scripts/plane_assumption_files.json`); the family was added after the old
-- engine was retired (hub task 716, 25 Nov 2026), so there is no old model to
-- compare it with.
noncomputable def model_sequential : Model :=
  Assemble.Plane.Compose.composeT axes_sequential goal_sequential parts_sequential rfl

/-- The team belongs to the instance. -/
theorem model_sequential_teamAt (u : model_sequential.Algo) (w : model_sequential.World) :
    model_sequential.teamAt u w = model_sequential.team w := rfl

end MobilityMatters.Survey.UniversalPatternFormation.Models
