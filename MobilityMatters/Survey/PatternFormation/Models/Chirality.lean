module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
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
# The model of the variant `chirality` of the family `pattern-formation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.PatternFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **axes** of the variant "ASYNC with common chirality" of the family
`pattern-formation`, as the survey records them: `body = point`,
`faults = none`, `frames = chirality`, `opacity = transparent`,
`visibility = unlimited`. The axes the variant does not record are the
defaults of the family. The source fixes `multiplicity = strong`, which the
survey does **not record** (`PlaneAxes.unrecorded`): [Cicerone2021Solving]
p.88179: global-strong multiplicity detection. -/
def axes_chirality : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .chirality
  movement := .nonRigid 1
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unrecorded := ["multiplicity"]

/-- The **goal** of the variant "ASYNC with common chirality" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2). -/
def goal_chirality : PlaneGoal where
  family := .patternFormation
  reading := .terminating
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant "ASYNC with common
chirality" of the family `pattern-formation`: one value file per axis of the
model and the goal of the family, read with the variant's goal record (the
split of the engine by assumption, `scripts/plane_assumption_files.json`, 13
Nov 2026). -/
noncomputable def parts_chirality : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goal_chirality

/-- The **model** of the variant "ASYNC with common chirality" of the family
`pattern-formation`: the robots form the pattern of the instance and keep it
([Suzuki1999Formation], §2).

**The model of [Cicerone2021Solving] (Thm 6.12, §VI p.88202),
[Cicerone2020Methodology] (Thm 3) and [Dieudonne2010Leader] (Thm 2), and its
reading here** (hub task 305).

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
* common chirality: `frames = chirality` (direct similarities);
* global strong multiplicity detection ([Cicerone2021Solving] p.88179,
  [Cicerone2020Methodology]): `multiplicity = strong`, fixed by the sources
  and **not recorded by the survey**;
* the goal: "R(t) is similar to F and no robots move after t"
  ([Cicerone2021Solving] §III-A p.88180), the similarity including
  reflections: `GoalTerminating` (until hub task 305 the reading was
  `GoalDirect`, which forbade reflections and did not require the robots to
  stop);
* `n ≥ 3` ([Cicerone2021Solving] §IV p.88182; [Cicerone2020Methodology] §5):
  in the class `ChiralityFormable` of the rows, with `ρ(R) ∣ ρ(F)`.
* [Dieudonne2010Leader] is read with **stronger robots than its source**:
  the source has no multiplicity detection, a set pattern (Def. 2) and a
  direct similarity ("translated, rotated, and scaled"); here multiplicity
  detection is strong and the goal admits reflections, so its row (class
  `DieudonneClass`: `n ≥ 4`, a set pattern, `ρ(R) = 1` ) is implied by the
  source's positive result, not equal to it; frames may also change at every
  activation, which the source does not state ([Dieudonne2010Leader] §2,
  CORDA: "Each robot has its own local coordinate system and unit measure";
  engine finding PE-frames-per-activation, D1), so the implication needs an
  algorithm whose destination depends only on the observed configuration up
  to direct similarity (true of Algorithm 1, which works in the SEC-based
  agreed frame);
* the [Fujinaga2015Pattern] row is NOT STATED (fixed local frames in the
  source, a disputed proof, content subsumed by [Cicerone2021Solving]).

The model is assembled from the axes of the variant and from the goal of the
variant; it is the model the survey's claims of the variant are stated over.
The **team** is supplied by the instance, and the program is uniform across
teams; the **fault budget** is the one of the variant. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/plane_assumption_files.json` ); it
-- is the model `assembleT axes_chirality goal_chirality` of the old engine, by
-- `rfl` (`Assemble/Plane/SplitCheckVariants.lean`).
noncomputable def model_chirality : Model :=
  Assemble.Plane.Compose.composeT axes_chirality goal_chirality parts_chirality rfl

/-- The team belongs to the instance. -/
theorem model_chirality_teamAt (u : model_chirality.Algo) (w : model_chirality.World) :
    model_chirality.teamAt u w = model_chirality.team w := rfl

end MobilityMatters.Survey.PatternFormation.Models
