module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The model of the variant `async_disoriented` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "ASYNC, no agreement on coordinates" of the
family `pattern-formation`, as the survey records them: `body = point`,
`faults = none`, `opacity = transparent`, `visibility = unlimited`. The axes
the variant does not record are the defaults of the family. The source fixes
`multiplicity = strong`, which the survey does **not record**
(`PlaneAxes.unrecorded`): [Cicerone2019Asynchronous] p.5: each robot "has the
(strong) multiplicity detection ability and can count the number of robots
sharing a location". -/
def axes_async_disoriented : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unrecorded := ["multiplicity"]

/-- The **goal** of the variant "ASYNC, no agreement on coordinates" of the
family `pattern-formation`: the robots form the pattern of the instance and
keep it ([Suzuki1999Formation], §2). -/
def goal_async_disoriented : PlaneGoal where
  family := .patternFormation
  reading := .terminating
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "ASYNC, no agreement on
coordinates" of the family `pattern-formation`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_async_disoriented : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_async_disoriented

/-- The **model** of the variant "ASYNC, no agreement on coordinates" of the
family `pattern-formation`: the robots form the pattern of the instance and
keep it ([Suzuki1999Formation], §2).

**The model of [Cicerone2019Asynchronous] (Thm 1, §1.2 p.4) and
[Flocchini2008Arbitrary] (Thms 2.1 and 7.1), and its reading here** (hub
task 305).

* point robots, unlimited visibility, transparent, fault-free, anonymous,
  oblivious, deterministic (all sources): `body = point`,
  `visibility = unlimited`, `opacity = transparent`, `faults = none`,
  `ids = anonymous`, `memory = oblivious`, `algorithm = deterministic`;
* ASYNC (all sources): `scheduler = async`, the event runs of the plane
  engine;
* non-rigid moves with an unknown minimum distance ν > 0:
  `movement = non-rigid` (`.nonRigid 1`), equivalent under the variable unit
  since the admitted starts are closed under scaling;
* local frames may change from one cycle to the next
  ([Cicerone2019Asynchronous] p.4; [Cicerone2020Methodology] §2.1): the
  frames are chosen by the adversary at every Look;
* the instance: a start of `n` robots at distinct points
  ([Cicerone2019Asynchronous] Def. 1) and a pattern multiset `F` with
  `|F| = |R|`, multiplicities allowed;
* no time measure in any source ("a finite number of cycles"): the rows read
  `Bound.finite`;
* the sources state characterisations over (start, pattern), so the result
  rows and the colour optimality are stated on a class of instances
  (`ClaimTOn`, the classes of `Survey/PatternFormation/Goal.lean`:
  `IsLeaderConfig`, `ChiralityFormable`, `DieudonneClass` ); the class
  predicates `symmetricity` and `IsLeaderConfig` are statements only.
* no agreement on coordinates, no chirality: `frames = none` (any
  similarity, reflections included);
* strong multiplicity detection ([Cicerone2019Asynchronous] p.5):
  `multiplicity = strong`, fixed by the source and **not recorded by the
  survey**. [Flocchini2008Arbitrary] assumes none; its impossibility (Thm
  7.1) stays true, since every configuration of its run is a regular n-gon
  or a point;
* the goal: the robots form a configuration similar to `F`, reflections
  allowed, and stop (§2 p.5): `GoalTerminating`.

Rows: [Cicerone2019Asynchronous] on the leader configurations
(`IsLeaderConfig`, Def. 6); [Flocchini2008Arbitrary] Thm 7.1 as `QuestionT`;
the Flocchini result row NOT STATED (no positive result in this variant).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_async_disoriented goal_async_disoriented` of the
-- old engine, by `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_async_disoriented : Model :=
  Assemble.Plane.Compose.composeT axes_async_disoriented goal_async_disoriented parts_async_disoriented rfl

/-- The team belongs to the instance. -/
theorem model_async_disoriented_teamAt (u : model_async_disoriented.Algo) (w : model_async_disoriented.World) :
    model_async_disoriented.teamAt u w = model_async_disoriented.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
