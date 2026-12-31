module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.Claims.CircleFormation
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Survey.PatternFormation.Goal
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are the
files `*Model.lean` in `MobilityMatters/Survey/CircleFormation/`.
-/

/-!
# Circle formation: the goal of the family, its measures and its defaults

The survey's family `circle-formation` (`data/problems/circle-formation.json`,
model `mobile-robots-in-the-plane`) is the family of **mobile robots in the
plane** that must reach **distinct points of one common circle** and **stay**
there: "$n$ robots start at distinct points and must reach a configuration in
which all of them lie on one circle, at distinct points, and stay there".

The **robots** are points of the plane; they are **identical** and
**anonymous**, and the **scheduler** -- the adversary that decides the
**activation** of each robot -- may be **ASYNC** (each phase of each
**Look–Compute–Move** cycle takes any finite time) or **SSYNC**.  What changes
from one variant to another is mostly what the robots are *allowed* to do --
whether they agree on a **local coordinate system**, whether their moves are
**rigid**, and so on -- but the sources of the two variants also read "stay
there" differently: the ASYNC source of the variant `basic` freezes the robots
on the circle, and the SSYNC sources of the variant `ssync` keep them moving on
it for ever (see "The goal of each variant" below).

This file writes the **goal** of the family **once**, together with its
**measures** and its **defaults**, on top of `MobilityMatters.Common.Goals` (the
temporal vocabulary shared by every model) and `MobilityMatters.Common.Round`
(the Look–Compute–Move engine), reusing the **spec predicate** of the family,
`MobilityMatters.Specs.FormsCircle` (`MobilityMatters/Specs/Plane.lean`, tagged
`-- problem: circle-formation`).

## The goal

The specification of the family says that the robots *reach* distinct points of
one circle and *stay there*.  The two halves are read here as:

* the **configuration** is a set of `n` **distinct** points on one circle
  (`IsCircle`): a centre `o`, a radius `r > 0`, and every robot at distance `r`
  from `o`;
* the robots **keep** it: from some round on the configuration does not change
  (`FinishedAt`).

The survey's own **precondition** -- the robots start at **distinct** points -- is
a condition on the **instance**, not on the goal: it is recorded in `Instance`,
and the family's goal `GoalFrom` quantifies over the starts that satisfy it.
The precondition is not cosmetic: two robots that start at the same point get
the same **snapshot**, and if the adversary gives them the same **local
coordinate system** and activates them together, they move together for ever,
so the circle, which has `n` distinct points, is never formed.

The survey's **uniform circle formation** -- the sibling family
`uniform-circle-formation`, which asks for the vertices of a regular `n`-gon
instead of the points of a circle -- is the *stronger* task; the family
`circle-formation` is its **special case**.  The two specifications are the
`FormsCircle` and the `FormsRegularPolygon` of `MobilityMatters/Specs/Plane.lean`;
the vertices of a regular `n`-gon lie on the circle of the same centre and
radius (`dist_ngonVertex`), and the distinctness of those vertices is the
business of the sibling family.

| reading | the goal | Lean |
|---|---|---|
| the goal of a run | the robots reach distinct points of one circle and keep them | `Goal` (= `Specs.FormsCircle`) |
| the goal of one instance | the run starts at the instance's start and meets the goal | `Instance.goal` |
| the goal of the family | from every start at **distinct** points, the robots form a circle and keep it | `GoalFrom` |
| the goal on one circle, without freezing | from some round on, the robots stand at distinct points of one fixed circle in every round, and may move on it | `GoalOnCircle` |

## The goal of each variant

The file gives **one definition per goal variant**:

* `GoalBasic` **is** the goal of the family, `Goal` (`goalBasic_iff`): its source,
  [Flocchini2017Uniform], p. 6, asks for "a time t* such that the robots are frozen
  at the vertices of a regular n-gon at every time t ⩾ t*", which implies `Goal`;
* `GoalSsync` is `GoalOnCircle` (`goalSsync_iff`), **not** the frozen `Goal`
  (contract #179, G1, approved 18 Nov 2026).  The SSYNC sources define the problem
  without freezing: [Defago2008NonUniform], Problem 3.2 (p. 8), asks only to
  "eventually form a non-degenerate circle", and its Theorem 5.15 (p. 20) gives "a
  time after which all robots are located on the boundary of a circle ... and this
  situation is stable", the robots then converging towards a uniform distribution
  on that circle without reaching it (§5.5, p. 21); [Defago2002Circle], p. 97,
  "forms a circle within finite time, and asymptotically converges toward" a
  uniform one.  Under the frozen `Goal` those algorithms solve nothing.  The frozen
  goal implies the goal on one circle (`goal_imp_goalOnCircle`,
  `goalSsync_of_goal`), and the implication is strict (`goalOnCircle_turnOnCircle`,
  `turnOnCircle_not_goal`).

## The measures

* **Time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done;
  'finite' when only solvability is known" (`circle-formation.json`, `measures`).
  The task is done in the first round in which the robots stand at distinct
  points of one circle *and keep them*: this is `CircleTime`, the least such
  round.  Under **SSYNC** a round is one **Look–Compute–Move** cycle of every
  activated robot; under **ASYNC** -- the scheduler of the standard variant --
  the measure is the number of **epochs**, `EpochTime`, and the relation between
  the asynchronous schedule and the rounds it induces is left to the domain
  layer (the **epoch index** `ep` is read through `EpochIndex`, the one of the
  sibling family `pattern-formation`).
  Both measures read the **frozen** goal `Goal`, the goal of the variant `basic`.
  The variant `ssync` reads `GoalOnCircle`, and its time is `OnCircleTime`: the
  first round from which the robots are at distinct points of one fixed circle
  (`OnCircleFrom`), so that the rows' `Bound.finite` reads the goal of the variant
  (hub task 352, item F).  The survey does not analyse it ("Time not analysed.");
  under SSYNC the epochs are the rounds.
* **Colours**: "colours of the light per robot (0 for oblivious robots)".  It is
  the measure of the sibling family `pattern-formation`
  (`MobilityMatters.Survey.PatternFormation.Colours`), which reads the light model
  of the plane: the robots of this family are **oblivious** -- they carry no
  light at all (`Plane.OBLOT`) -- and the measure is then `0`.

## The variants of the family, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/circle-formation.json`); the axes the variant does not mention
take the value of the **defaults** below.  The last column gives, for every
axis, the Lean component that realises the value: an existing definition of
`Common`, `Plane` or `Specs`, or PENDING with the layer file it will come from.
The parameter that a component needs is written next to it:
`Plane.NonRigidMove` needs the minimum move `δ > 0`.

| variant | assumptions (JSON) | Lean component or PENDING (with the layer file) |
|---|---|---|
| `basic` (the **standard** variant) | body=point; visibility=unlimited; opacity=transparent; faults=none | goal `GoalBasic`; body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; measures `CircleTime`, `EpochTime`, `Colours`; defaults `defaultAssumptions`; the **goal reading** of the plane assembler → `Assemble/Plane/Assumptions/Family/CircleFormation/Goal.lean` (`meaningOf false`, hub task 352); the **model** → **PENDING** `model_basic` of `Survey/CircleFormation/Models/Basic.lean` (generated at the coordinator's step 2b of hub task 352, with the `PlaneFamily.circleFormation` constructor of `Assemble/Plane/Core.lean`) |
| `ssync` | body=point; visibility=unlimited; opacity=transparent; faults=none; scheduler=ssync | goal `GoalSsync` (= `GoalOnCircle`, not frozen; from a round on: `OnCircleFrom`); scheduler=ssync→`Schedule.IsSSync`; measure `OnCircleTime`; instance goal `Instance.goalOnCircle`, `GoalOnCircleFrom`, `ExecGoalOnCircle`; goal reading `meaningOf true`; the **model** → **PENDING** `model_ssync` of `Survey/CircleFormation/Models/Ssync.lean` (hub task 352, step 2b); the other axes as in `basic` |

The JSON records only the axes that a variant fixes; the ones in brackets come
from the title of the variant or from the paper it cites, and are the level-`0`
values of the axes of the plane model: `memory = oblivious`, `frames = none`,
`movement = non-rigid`, `multiplicity = none`, `algorithm = deterministic` and
`ids = anonymous`.  The family **ignores no axis** (`ignore_axes` is empty):
every axis is either recorded by a variant or fixed by the defaults.

The **preconditions** the papers record are *not* part of the model:
[Defago2002Circle] proves the *introductory* result of the `ssync` variant
"with proofs only sketched" (as [Defago2008NonUniform], p. 3, states), and its
robots move "within one distance unit of the previous position, as measured by
ri's own coordinate system" (p. 98): a **capped step**, not an adversarial
non-rigid move.  The *best* result of that variant, [Defago2008NonUniform]
(Theorem 5.15, p. 20), **assumes a common chirality** ("robots agree on the
chirality of the system", §3.1, p. 6) and a capped step ("In every single
activation, a robot ri can travel at most by a distance δri > 0", p. 6) instead of
adversarial non-rigid moves.  The variant is **not** strengthened (contract #179,
Q3, approved 18 Nov 2026): the two results are stated under these hypotheses as
**preconditions** -- the capped step for [Defago2002Circle] and
[Defago2008NonUniform], chirality for [Defago2008NonUniform] -- once the model of
the variant exists (task #352); the sketched proof is a status of the source, not
of the statement.  Every algorithm that meets the frozen goal in ASYNC -- that of
[Flocchini2017Uniform] -- also meets `GoalSsync` under SSYNC without any
precondition (`goalSsync_of_goal`).

Four components of the family are still missing, and are marked **PENDING**:

* the **assembler** of the plane model -- the `assemble` of `DESIGN.md`,
  §"Layer 2", which turns the values of the axes into a `Formalization.Model` -- is
  being written in `MobilityMatters/Assemble/Plane.lean`, and the goal of the family
  `circle-formation` is not yet one of the goals it packages (`PlaneFamily`): the
  goal of the family is the one of this file, and the assembler has to call it;
* the **model** of each of the two variants -- a `Formalization.Model` whose
  `assumptions` are `Claims.circle_formation.assumptions_<variant>` and whose
  `goal` and `Solves` read the goal of this file -- is **PENDING**
  (`MobilityMatters/Survey/CircleFormation/<Variant>.lean`);
* the **epoch index** of an asynchronous execution -- the round at which each epoch
  ends, an epoch being an interval in which every robot completes one cycle -- is
  **PENDING** (the model layer: the engine of `Common/Round.lean` leaves the
  relation between a schedule and the rounds it induces to the domain layer);
* the **smallest enclosing circle** (SEC) of a configuration, which the algorithm
  of [Flocchini2017Uniform] computes and never changes, and the **exclusive
  zones** of [Defago2008NonUniform], are **PENDING** (the model layer: they are
  conditions on the *configuration*, used by the algorithms, not by the goal).

## What is proved here

* the goal of the family **is** the specification `Specs.FormsCircle`, and it
  says that there is a round in which the configuration is `n` distinct points
  of one circle and the robots keep it (`formsCircle_iff`);
* the goal of the variant `basic` is the goal of the family (`goalBasic_iff`);
  the goal of the variant `ssync` is the goal on one circle (`goalSsync_iff`,
  `goalOnCircle_iff`), which the frozen goal implies (`goal_imp_goalOnCircle`,
  `goalSsync_of_goal`) and which robots turning for ever on a circle meet without
  meeting the frozen goal (`goalOnCircle_turnOnCircle`, `turnOnCircle_not_goal`);
* the goal of the family gives the goal of every instance
  (`goalFrom_imp_instanceGoal`);
* the goal of the family is the temporal goal "from some round on, the
  configuration is a set of distinct points on one circle"
  (`goal_imp_eventuallyForever`, and `goalOnCircle_imp_eventuallyForever` for the
  goal on one circle), and the goal says that the configuration does
  not change from that round on (`goal_imp_eventuallyConstant`);
* the **vertices of a regular `n`-gon lie on a circle** (`dist_ngonVertex`):
  the stronger task of the sibling family reaches a circle as well;
* the measures are measures: the circle time is the least round in which the
  task is done (`circleTime_spec`, `circleTime_le`, `circleTime_eq_zero`), the
  epoch time is the epoch in which it is done (`epochTime_le`), and the colour
  measure is `0` without a light (`colours_oblivious`, `colours_of_light`);
* **non-vacuity**: every goal is **satisfiable** on a trivial instance -- the `n`
  robots that already stand at distinct points of the unit circle and never move
  (`goal_satisfiable`, `goalBasic_satisfiable`, `goalSsync_satisfiable`,
  `goalOnCircle_satisfiable`), and
  any configuration that already is on a circle is such an instance
  (`goal_satisfiable_of_isCircle`);
* **non-triviality**: no goal is met by every run -- the robots that walk for ever
  never settle on a circle (`goal_not_trivial`, `goalOnCircle_not_trivial` and
  the readings of the variants), and the robots that all stand at one and the same
  point never form a circle (`goal_not_allAt`, `goalOnCircle_not_allAt` and the
  readings of the variants), which is the survey's own remark that
  two robots on one point can never be separated ([Flocchini2017Uniform]);
* the **defaults** of the family are the values of the eleven axes, the survey's
  `standard` values together with the value of each axis the standard variant
  leaves out (`defaultAssumptions`, `defaultAssumptions_agrees`,
  `defaultAssumptions_contains`), and the family **ignores no axis**
  (`ignoredAxes_empty`).

The survey's results themselves -- that a circle can be formed by oblivious,
disoriented robots in ASYNC with non-rigid moves ([Flocchini2017Uniform],
Theorem 6.1, p. 76, which forms a *uniform* circle and hence a circle; it rests on
the case `n = 4` cited from its reference [21], not proved there), and that in
SSYNC a circle can be formed and the robots then converge towards a uniform one
([Defago2002Circle], [Defago2008NonUniform]) -- are **not** proved here: they
are statements about *algorithms*, and the models of the variants, with their
schedules, their frames and their snapshots, are built in the layer above this
one (`MobilityMatters/Survey/CircleFormation/<Variant>.lean`).

[Flocchini2017Uniform]: https://arxiv.org/abs/1407.5917
[Defago2002Circle]: https://doi.org/10.1145/584490.584509
[Defago2008NonUniform]: https://doi.org/10.1007/978-3-540-78205-0_9
[Suzuki1999Formation]: https://doi.org/10.1137/S009753979628292X
-/

namespace MobilityMatters.Survey.CircleFormation

open Classical
open MobilityMatters.Common (System Algorithm Execution)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization

variable {n : ℕ}

/-! ## The goal of the family -/

-- problem: circle-formation
/-- **The goal of the family `circle-formation`**: the robots reach **distinct
points of one common circle** -- of any centre and of any radius -- and they stay
there.

This is the specification of the family, `MobilityMatters.Specs.FormsCircle`
(`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: circle-formation`),
which the survey's statement fixes: "$n$ robots start at distinct points and must
reach a configuration in which all of them lie on one circle, at distinct points,
and stay there".  The **precondition** -- the robots start at *distinct* points
-- is a condition on the instance, and it is recorded in `Instance`. -/
def Goal (c : ℕ → Config n) : Prop := Specs.FormsCircle c

/-- The goal of the family is the specification of the family. -/
theorem goal_iff_formsCircle {c : ℕ → Config n} : Goal c ↔ Specs.FormsCircle c := Iff.rfl

/-! ### The goal of each variant -/

/-- **The goal of the variant `basic`** of the family (the **standard** variant,
`data/problems/circle-formation.json`): the goal of the family.  The **scheduler**
is an assumption, not a goal: what the robots must achieve does not depend on
it, and what changes from one scheduler to another is what they *may* do. -/
def GoalBasic (c : ℕ → Config n) : Prop := Goal c

/-- The goal of the variant `basic` is the goal of the family. -/
theorem goalBasic_iff {c : ℕ → Config n} : GoalBasic c ↔ Goal c := Iff.rfl

/-! The goal of the variant `ssync`, `GoalSsync`, is **not** the frozen goal of the
family: it reads `GoalOnCircle` below (contract #179, approved 18 Nov 2026), and is
defined after the configuration-level predicate `IsCircle` it is written with. -/

/-! ## The configuration that is on a circle -/

/-- A configuration **is** a set of `n` **distinct** points of one circle: there
are a centre `o`, a radius `r > 0`, and every robot stands at the distance `r`
from `o`.  The distinctness is the survey's own requirement ("all of them lie
on one circle, at distinct points"). -/
def IsCircle (cfg : Config n) (o : P) (r : ℝ) : Prop :=
  0 < r ∧ Function.Injective cfg ∧ ∀ i, dist (cfg i) o = r

/-- The configuration stands on **some** circle: the configuration-level half of
the goal, with the centre and the radius left to the statement. -/
def OnCircle (cfg : Config n) : Prop := ∃ o r, IsCircle cfg o r

/-- The goal of the family says that there is a round in which the configuration
is a set of distinct points on one circle, and that the robots keep it for ever. -/
theorem formsCircle_iff {c : ℕ → Config n} :
    Goal c ↔ ∃ T o r, IsCircle (c T) o r ∧ ∀ t ≥ T, c t = c T := by
  constructor
  · rintro ⟨T, o, r, hr, hinj, hon, hstay⟩
    exact ⟨T, o, r, ⟨hr, hinj, hon⟩, hstay⟩
  · rintro ⟨T, o, r, ⟨hr, hinj, hon⟩, hstay⟩
    exact ⟨T, o, r, hr, hinj, hon, hstay⟩

/-- The robots have **finished** the task in round `t`: the configuration of round
`t` is a set of distinct points on one circle, and the robots keep it for ever. -/
def FinishedAt (c : ℕ → Config n) (t : ℕ) : Prop :=
  ∃ o r, IsCircle (c t) o r ∧ ∀ t' ≥ t, c t' = c t

/-- The goal of the family says that the task is **finished** in some round. -/
theorem goal_iff_finishedAt {c : ℕ → Config n} :
    Goal c ↔ ∃ t, FinishedAt c t := by
  constructor
  · rintro ⟨T, o, r, hr, hinj, hon, hstay⟩
    exact ⟨T, o, r, ⟨hr, hinj, hon⟩, fun t' ht' => hstay t' ht'⟩
  · rintro ⟨t, o, r, ⟨hr, hinj, hon⟩, hstay⟩
    exact ⟨t, o, r, hr, hinj, hon, hstay⟩

/-- **The goal of the family is the temporal goal "from some round on, the
configuration is a set of distinct points on one circle"**: the circle the
robots keep is the one of the round in which they settle, and they never leave
it. -/
theorem goal_imp_eventuallyForever {c : ℕ → Config n} (h : Goal c) :
    EventuallyForever c OnCircle := by
  obtain ⟨T, o, r, hr, hinj, hon, hstay⟩ := h
  refine ⟨T, fun t ht => ⟨o, r, hr, ?_, ?_⟩⟩
  · intro i j hij
    have h1 : c t i = c T i := by rw [hstay t ht]
    have h2 : c t j = c T j := by rw [hstay t ht]
    rw [h1, h2] at hij
    exact hinj hij
  · intro i
    have h1 : c t i = c T i := by rw [hstay t ht]
    rw [h1]
    exact hon i

/-- **The goal of the family says that the configuration does not change from
the round the task is finished on**: the robots *stay* on the circle. -/
theorem goal_imp_eventuallyConstant {c : ℕ → Config n} (h : Goal c) :
    ∃ T, ∀ t ≥ T, c t = c T := by
  obtain ⟨T, o, r, hr, hinj, hon, hstay⟩ := h
  exact ⟨T, hstay⟩

/-! ### The goal on one circle, without freezing (the variant `ssync`) -/

/-- **The robots are eventually and for ever at distinct points of one fixed
circle**, and may keep moving *on* it: there are a round `T`, a centre `o` and a
radius `r > 0` such that in every round `t ≥ T` the robots stand at `n`
**distinct** points at the distance `r` from `o`.

This is the goal that the algorithms of the variant `ssync` reach.
[Defago2008NonUniform], Problem 3.2 (p. 8), asks the robots only to "eventually
form a non-degenerate circle", and Theorem 5.15 (p. 20) proves "There is a time
after which all robots are located on the boundary of a circle (Lemma 5.13), and
this situation is stable (Lemma 5.14)"; the robots then keep moving on that circle
and "converge toward a uniform distribution" without reaching it (§5.5, p. 21;
"only provides an asymptotic solution", p. 5).  [Defago2002Circle], p. 97, says the
same: the algorithm "forms a circle within finite time, and asymptotically
converges toward ... uniformly distributed".  The circle is **fixed** (Lemma 5.14
keeps every robot on the smallest enclosing circle, so its centre and radius do
not change), which is why `o` and `r` are chosen once; the points are **distinct**
in every round ([Defago2008NonUniform], p. 6: the robots start at distinct points
and the algorithm must "ensure that it remains so").  The frozen goal of the
family, `Goal`, implies it (`goal_imp_goalOnCircle`). -/
def GoalOnCircle (c : ℕ → Config n) : Prop :=
  ∃ T o r, 0 < r ∧ ∀ t ≥ T, Function.Injective (c t) ∧ ∀ i, dist (c t i) o = r

/-- `GoalOnCircle` says that from some round on the configuration is a set of
distinct points of **one fixed** circle. -/
theorem goalOnCircle_iff {c : ℕ → Config n} :
    GoalOnCircle c ↔ ∃ T o r, ∀ t ≥ T, IsCircle (c t) o r := by
  constructor
  · rintro ⟨T, o, r, hr, h⟩
    exact ⟨T, o, r, fun t ht => ⟨hr, (h t ht).1, (h t ht).2⟩⟩
  · rintro ⟨T, o, r, h⟩
    exact ⟨T, o, r, (h T le_rfl).1, fun t ht => ⟨(h t ht).2.1, (h t ht).2.2⟩⟩

/-- **The frozen goal of the family implies the goal on one circle**: robots that
stand still at distinct points of one circle from round `T` on are, in every round
from `T` on, at distinct points of that circle. -/
theorem goal_imp_goalOnCircle {c : ℕ → Config n} (h : Goal c) : GoalOnCircle c := by
  obtain ⟨T, o, r, hr, hinj, hon, hstay⟩ := h
  refine ⟨T, o, r, hr, fun t ht => ⟨?_, ?_⟩⟩
  · rw [hstay t ht]
    exact hinj
  · intro i
    rw [hstay t ht]
    exact hon i

/-- The goal on one circle gives the temporal goal "from some round on, the
configuration is a set of distinct points on one circle". -/
theorem goalOnCircle_imp_eventuallyForever {c : ℕ → Config n} (h : GoalOnCircle c) :
    EventuallyForever c OnCircle := by
  obtain ⟨T, o, r, h⟩ := goalOnCircle_iff.mp h
  exact ⟨T, fun t ht => ⟨o, r, h t ht⟩⟩

/-- **The goal of the variant `ssync`** of the family: the robots are eventually
and for ever at distinct points of one fixed circle, `GoalOnCircle`, and need not
stand still.  It is **not** the frozen goal `Goal` of the family: the SSYNC sources
define the problem without freezing ([Defago2008NonUniform], Problem 3.2, p. 8;
[Defago2002Circle], p. 97), and their algorithms keep the robots moving on the
circle for ever, so under `Goal` they would solve nothing (contract #179, G1,
approved 18 Nov 2026).  The frozen goal implies it (`goalSsync_of_goal`), so every
algorithm that meets `Goal` -- for example the ASYNC algorithm of
[Flocchini2017Uniform], which also runs under SSYNC -- meets `GoalSsync`. -/
def GoalSsync (c : ℕ → Config n) : Prop := GoalOnCircle c

/-- The goal of the variant `ssync` is the goal on one circle. -/
theorem goalSsync_iff {c : ℕ → Config n} : GoalSsync c ↔ GoalOnCircle c := Iff.rfl

/-- **The frozen goal of the family gives the goal of the variant `ssync`**. -/
theorem goalSsync_of_goal {c : ℕ → Config n} (h : Goal c) : GoalSsync c :=
  goal_imp_goalOnCircle h

/-- **From round `T` on, the robots are at distinct points of one fixed circle**:
there are a centre `o` and a radius `r > 0` such that in every round `t ≥ T` the
robots stand at distinct points at the distance `r` from `o`.  It is `GoalOnCircle`
with its round named, the analogue of `FinishedAt` for the goal of the variant
`ssync` (hub task 352, item F), and what the time `OnCircleTime` reads. -/
def OnCircleFrom (c : ℕ → Config n) (T : ℕ) : Prop :=
  ∃ o r, 0 < r ∧ ∀ t ≥ T, Function.Injective (c t) ∧ ∀ i, dist (c t i) o = r

/-- The goal on one circle says that the robots are on one fixed circle from some
round on. -/
theorem goalOnCircle_iff_onCircleFrom {c : ℕ → Config n} :
    GoalOnCircle c ↔ ∃ T, OnCircleFrom c T :=
  ⟨fun ⟨T, o, r, hr, h⟩ => ⟨T, o, r, hr, h⟩, fun ⟨T, o, r, hr, h⟩ => ⟨T, o, r, hr, h⟩⟩

/-- Robots on one fixed circle from round `T` on are on it from every later round on. -/
theorem onCircleFrom_mono {c : ℕ → Config n} {T T' : ℕ} (h : OnCircleFrom c T)
    (hT : T ≤ T') : OnCircleFrom c T' := by
  obtain ⟨o, r, hr, h⟩ := h
  exact ⟨o, r, hr, fun t ht => h t (le_trans hT ht)⟩

/-- Robots that have **finished** in round `T` (frozen on a circle) are on that circle
from round `T` on. -/
theorem finishedAt_imp_onCircleFrom {c : ℕ → Config n} {T : ℕ} (h : FinishedAt c T) :
    OnCircleFrom c T := by
  obtain ⟨o, r, ⟨hr, hinj, hon⟩, hstay⟩ := h
  refine ⟨o, r, hr, fun t ht => ⟨?_, fun i => ?_⟩⟩
  · rw [hstay t ht]
    exact hinj
  · rw [hstay t ht]
    exact hon i

/-! ## The instances: the robots start at distinct points -/

/-- An **instance** of circle formation: `n` robots start at the points of
`start`, which are **distinct**.  The distinctness is the survey's precondition
("$n$ robots start at distinct points"); it is what makes the task solvable at
all, since two robots on one point can never be separated
([Flocchini2017Uniform]). -/
structure Instance (n : ℕ) where
  /-- the initial configuration of the robots -/
  start : Config n
  /-- the robots start at distinct points -/
  distinct : Function.Injective start

/-- **The goal of one instance**: the run starts at the configuration of the
instance, and the robots form a circle and stay there. -/
def Instance.goal (inst : Instance n) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ Goal c

/-- **The goal of the family**, over a family of runs: from every start at
**distinct** points, the robots form a circle and stay there.  This is the
survey's statement, with its precondition made explicit. -/
def GoalFrom (runs : Config n → ℕ → Config n) : Prop :=
  ∀ start : Config n, Function.Injective start → Goal (runs start)

/-- The family of runs **starts where it is said to**: the run for the start `s`
begins in the configuration `s`.  This is a condition on the *model* of the
variant -- the initial configuration of the execution -- and not on the goal. -/
def StartsAt (runs : Config n → ℕ → Config n) : Prop :=
  ∀ start : Config n, (runs start) 0 = start

/-- **The goal of the family gives the goal of every instance**: from every start,
the run for that start forms the circle and keeps it. -/
theorem goalFrom_imp_instanceGoal {runs : Config n → ℕ → Config n} (h : GoalFrom runs)
    (hs : StartsAt runs) (inst : Instance n) : inst.goal (runs inst.start) :=
  ⟨hs inst.start, h inst.start inst.distinct⟩

/-! ### The same, for the goal on one circle (the variant `ssync`, hub task 352) -/

/-- **The goal of one instance, on one circle**: the run starts at the configuration
of the instance, and from some round on the robots are at distinct points of one
fixed circle (`GoalOnCircle`, the goal of the variant `ssync`). -/
def Instance.goalOnCircle (inst : Instance n) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ GoalOnCircle c

/-- **The goal on one circle**, over a family of runs: from every start at distinct
points, the robots are eventually and for ever at distinct points of one fixed circle. -/
def GoalOnCircleFrom (runs : Config n → ℕ → Config n) : Prop :=
  ∀ start : Config n, Function.Injective start → GoalOnCircle (runs start)

/-- **The goal on one circle gives the goal on one circle of every instance**. -/
theorem goalOnCircleFrom_imp_instanceGoalOnCircle {runs : Config n → ℕ → Config n}
    (h : GoalOnCircleFrom runs) (hs : StartsAt runs) (inst : Instance n) :
    inst.goalOnCircle (runs inst.start) :=
  ⟨hs inst.start, h inst.start inst.distinct⟩

/-- The frozen goal over a family of runs gives the goal on one circle. -/
theorem goalFrom_imp_goalOnCircleFrom {runs : Config n → ℕ → Config n} (h : GoalFrom runs) :
    GoalOnCircleFrom runs :=
  fun s hs => goal_imp_goalOnCircle (h s hs)

/-- The frozen goal of an instance gives its goal on one circle. -/
theorem Instance.goalOnCircle_of_goal (inst : Instance n) {c : ℕ → Config n}
    (h : inst.goal c) : inst.goalOnCircle c :=
  ⟨h.1, MobilityMatters.Survey.CircleFormation.goal_imp_goalOnCircle h.2⟩

/-! ## The geometry of a circle -/

/-- The **first coordinate** of a point of the plane: the number that says how far
the point is to the east.  Two points of the plane that are equal have the same
first coordinate. -/
theorem firstCoord_eq {x₁ y₁ x₂ y₂ : ℝ} (h : (!₂[x₁, y₁] : P) = !₂[x₂, y₂]) : x₁ = x₂ := by
  have h' : ![x₁, y₁] = ![x₂, y₂] := WithLp.toLp_injective 2 h
  have hh : (![x₁, y₁] : Fin 2 → ℝ) 0 = (![x₂, y₂] : Fin 2 → ℝ) 0 := congrArg (fun v => v 0) h'
  simpa only [Matrix.vecCons, Fin.cons_zero] using hh

/-- The **square of the norm** of a point of the plane, in its two coordinates:
the distance from the origin of the point `![a, b]` is `√(a² + b²)`. -/
theorem vec_norm_sq {a b : ℝ} : ‖(!₂[a, b] : P)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- The **point of the unit circle** with the parameter `t`: the stereographic
projection of `t` onto the circle.  Every real parameter gives a point of the
circle, and two non-negative parameters give two different points. -/
noncomputable def circlePoint (t : ℝ) : P :=
  !₂[(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)]

/-- **The point of the unit circle is on the unit circle**: it is at the distance
`1` from the origin. -/
theorem dist_circlePoint (t : ℝ) : dist (circlePoint t) 0 = 1 := by
  have h2 : dist (circlePoint t) 0 ^ 2 = (1 : ℝ) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, sub_zero]
    simp only [Fin.sum_univ_two]
    simp [circlePoint]
    field_simp
    ring
  have h0 : 0 ≤ dist (circlePoint t) 0 := dist_nonneg
  nlinarith

/-- **Two non-negative parameters give two different points of the circle**: the
stereographic projection is injective on the non-negative reals, which is where
the parameters of the robots of the trivial instance live. -/
theorem circlePoint_injective {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : circlePoint t = circlePoint s) : t = s := by
  have h0 : (circlePoint t).ofLp 0 = (circlePoint s).ofLp 0 :=
    congrArg (fun p : P => (p.ofLp : Fin 2 → ℝ) 0) h
  simp only [circlePoint, Matrix.vecCons, Fin.cons_zero] at h0
  have hden : (0:ℝ) < 1 + t ^ 2 := by positivity
  have hden' : (0:ℝ) < 1 + s ^ 2 := by positivity
  have hcross : (1 - t ^ 2) * (1 + s ^ 2) = (1 - s ^ 2) * (1 + t ^ 2) :=
    (div_eq_div_iff hden.ne' hden'.ne').mp h0
  have hsq : t ^ 2 = s ^ 2 := by nlinarith [hcross]
  have h3 : (t - s) * (t + s) = 0 := by nlinarith [hsq]
  rcases mul_eq_zero.mp h3 with hts | hts
  · exact sub_eq_zero.mp hts
  · have h1 : t = 0 := by linarith
    have h2 : s = 0 := by linarith
    exact h1.trans h2.symm

/-- **The vertices of a regular `n`-gon lie on a circle**: the `i`-th vertex of the
regular $n$-gon of centre `o` and radius `r` is at the distance `r` from `o`
(`ngonVertex` of `MobilityMatters/Specs/Plane.lean`).  This is why the *uniform*
circle formation of the sibling family `uniform-circle-formation` reaches a
circle as well. -/
theorem dist_ngonVertex (o : P) {r θ : ℝ} (hr : 0 < r) (i : Fin n) :
    dist (ngonVertex o r θ i) o = r := by
  have h2 : dist (ngonVertex o r θ i) o ^ 2 = r ^ 2 := by
    rw [dist_eq_norm]
    have hsub : ngonVertex o r θ i - o
        = !₂[r * Real.cos (θ + 2 * Real.pi * i / n), r * Real.sin (θ + 2 * Real.pi * i / n)] := by
      rw [ngonVertex, add_sub_cancel_left]
    rw [hsub, vec_norm_sq]
    have hcos : Real.cos (θ + 2 * Real.pi * i / n) ^ 2 + Real.sin (θ + 2 * Real.pi * i / n) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    nlinarith [hcos]
  have h0 : 0 ≤ dist (ngonVertex o r θ i) o := dist_nonneg
  nlinarith

/-! ## The measures -/

/-- The **circle time** of a run: the first round in which the task is **done** --
the robots stand at distinct points of one circle and they keep them for ever.
This is the survey's measure `time` for this family ("rounds (FSYNC, SSYNC) or
epochs (ASYNC) until the task is done"); the survey writes "finite" when only the
solvability of the task is known. -/
noncomputable abbrev CircleTime {n : ℕ} (c : ℕ → Config n) (h : Goal c) : ℕ :=
  Measures.firstTime (P := fun t => FinishedAt c t) (c := fun t => t)
    (goal_iff_finishedAt.mp h)

/-- In the round of the **circle time** the task is done. -/
theorem circleTime_spec {n : ℕ} {c : ℕ → Config n} {h : Goal c} :
    FinishedAt c (CircleTime c h) :=
  Measures.firstTime_spec (P := fun t => FinishedAt c t) (c := fun t => t) (h := goal_iff_finishedAt.mp h)

/-- The **circle time** is the least round in which the task is done. -/
theorem circleTime_le {n : ℕ} {c : ℕ → Config n} {h : Goal c} {t : ℕ}
    (ht : FinishedAt c t) : CircleTime c h ≤ t :=
  Measures.firstTime_le (P := fun t => FinishedAt c t) (c := fun t => t) (h := goal_iff_finishedAt.mp h) ht

/-- The **circle time** of a run that is already done in round `0` is `0`. -/
theorem circleTime_eq_zero {n : ℕ} {c : ℕ → Config n} {h : Goal c}
    (h0 : FinishedAt c 0) : CircleTime c h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := fun t => FinishedAt c t) (c := fun t => t) (h := goal_iff_finishedAt.mp h)).2 h0

/-- An **index of epochs** for the rounds of a run: `ep t` is the number of epochs
that are over when round `t` begins.  It is the epoch index of the sibling family
`pattern-formation` (`PatternFormation.EpochIndex`): under FSYNC and SSYNC the
epochs are the rounds themselves; under ASYNC an epoch is an interval of time in
which every robot completes one cycle, and the relation between the epochs of an
asynchronous schedule and the rounds of the Look–Compute–Move engine is left to
the domain layer. -/
abbrev EpochIndex := Measures.EpochIndex

/-- The **epoch time**: the number of **epochs** the algorithm needs.  This is the
measure `time` of the variant whose scheduler is ASYNC -- the standard one. -/
noncomputable abbrev EpochTime {n : ℕ} (c : ℕ → Config n) (h : Goal c) (ep : ℕ → ℕ) : ℕ :=
  Measures.epochTime ep (P := fun t => FinishedAt c t) (c := fun t => t)
    (goal_iff_finishedAt.mp h)

/-- The **epoch time** is no later than the epoch in which the task is done: the
task is done in the epoch `ep t` whenever it is done in the round `t`. -/
theorem epochTime_le {n : ℕ} {c : ℕ → Config n} {h : Goal c} {ep : ℕ → ℕ}
    (hep : EpochIndex ep) {t : ℕ} (ht : FinishedAt c t) : EpochTime c h ep ≤ ep t :=
  Measures.epochTime_le ep hep (h := goal_iff_finishedAt.mp h) ht

/-- The **time on one circle** of a run (the variant `ssync`, hub task 352, item F):
the first round from which the robots are at distinct points of one fixed circle
(`OnCircleFrom`).  It reads the goal of the variant, `GoalOnCircle`, and not the
frozen goal; under SSYNC the epochs are the rounds. -/
noncomputable abbrev OnCircleTime {n : ℕ} (c : ℕ → Config n) (h : GoalOnCircle c) : ℕ :=
  Measures.firstTime (P := fun t => OnCircleFrom c t) (c := fun t => t)
    (goalOnCircle_iff_onCircleFrom.mp h)

/-- From the round of the **time on one circle** on, the robots are on one fixed circle. -/
theorem onCircleTime_spec {n : ℕ} {c : ℕ → Config n} {h : GoalOnCircle c} :
    OnCircleFrom c (OnCircleTime c h) :=
  Measures.firstTime_spec (P := fun t => OnCircleFrom c t) (c := fun t => t)
    (h := goalOnCircle_iff_onCircleFrom.mp h)

/-- The **time on one circle** is the least such round. -/
theorem onCircleTime_le {n : ℕ} {c : ℕ → Config n} {h : GoalOnCircle c} {t : ℕ}
    (ht : OnCircleFrom c t) : OnCircleTime c h ≤ t :=
  Measures.firstTime_le (P := fun t => OnCircleFrom c t) (c := fun t => t)
    (h := goalOnCircle_iff_onCircleFrom.mp h) ht

/-- The **time on one circle** of a run on one fixed circle from round `0` on is `0`. -/
theorem onCircleTime_eq_zero {n : ℕ} {c : ℕ → Config n} {h : GoalOnCircle c}
    (h0 : OnCircleFrom c 0) : OnCircleTime c h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := fun t => OnCircleFrom c t) (c := fun t => t)
    (h := goalOnCircle_iff_onCircleFrom.mp h)).2 h0

/-- The time on one circle is at most the circle time of the frozen goal. -/
theorem onCircleTime_le_circleTime {n : ℕ} {c : ℕ → Config n} (h : Goal c) :
    OnCircleTime c (goal_imp_goalOnCircle h) ≤ CircleTime c h :=
  onCircleTime_le (finishedAt_imp_onCircleFrom circleTime_spec)

/-- The **colours** measure of the family: the number of colours of the light that
each robot carries.  It is the measure of the sibling family `pattern-formation`
(`MobilityMatters.Survey.PatternFormation.Colours`), which reads the light model
of the plane: the robots of this family are **oblivious** -- they carry no light
at all (`Plane.OBLOT`) -- and the survey counts no colour for them. -/
abbrev Colours := PatternFormation.Colours

/-- The robots of this family are **oblivious**: they carry no light at all, and
the colour measure is `0`. -/
theorem colours_oblivious (c : ℕ) : Colours OBLOT c = 0 :=
  PatternFormation.colours_oblivious c

/-- A robot that carries a light has one colour for each colour of the light. -/
theorem colours_of_light {c : ℕ} {m : LightModel} (hm : m.own || m.others) :
    Colours m c = c :=
  PatternFormation.colours_of_light hm

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The goal of the family, read on the **execution** of a Look–Compute–Move system
whose positions are points of the plane: the positions of the robots form a circle
and keep forming it.  The hypothesis `hpos` says that the positions of the
system are points of the plane; for the plane's own system (`Plane.planeSystem`,
in `Plane/LCM.lean`) it holds by definition, and the goal layer does not depend
on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (hpos : sys.Pos = P) : Prop :=
  Goal (fun t i => Eq.mpr hpos.symm (PatternFormation.Execution.positions e t i))

/-- The goal of the variant `ssync`, `GoalOnCircle`, read on the **execution** of a
Look–Compute–Move system whose positions are points of the plane (hub task 352). -/
def ExecGoalOnCircle {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (hpos : sys.Pos = P) : Prop :=
  GoalOnCircle (fun t i => Eq.mpr hpos.symm (PatternFormation.Execution.positions e t i))

/-- The frozen goal on an execution gives the goal on one circle on it. -/
theorem execGoal_imp_execGoalOnCircle {n : ℕ} {sys : System (Fin n)} {S : Type*}
    {alg : Algorithm sys S} {e : Execution sys alg} {hpos : sys.Pos = P}
    (h : ExecGoal e hpos) : ExecGoalOnCircle e hpos :=
  goal_imp_goalOnCircle h

/-! ## The defaults of the family -/

/-- The **level-0 value** of every axis of the model `mobile-robots-in-the-plane`:
the value that assumes nothing (`data/models/mobile-robots-in-the-plane.json`,
`axes`), in the order the survey records the axes (`axis_order`).  These are the
values the axes that a variant of the family does not record take. -/
def planeDefaults : Assumptions :=
  [("body", "fat"), ("visibility", "limited"), ("opacity", "opaque"),
    ("faults", "byzantine"), ("scheduler", "async"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **axes** of the model `mobile-robots-in-the-plane`: the names of the axes
of `planeDefaults`. -/
def planeAxes : List String := planeDefaults.map Prod.fst

/-- The **assumptions** of a variant of the family for a given **scheduler**: the
ones the survey records, completed by the level-0 value of every axis the variant
does not record.  The two variants of the family differ only on the **scheduler**
axis. -/
def variantAssumptionsOf (scheduler : String) : Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "none"), ("scheduler", scheduler), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **assumptions** of the variant `basic`: the ones the survey records for
it, completed by the level-0 value of every axis it does not record. -/
def basicAssumptions : Assumptions := variantAssumptionsOf "async"

/-- The **assumptions** of the variant `ssync`: the ones the survey records for
it, completed by the level-0 value of every axis it does not record. -/
def ssyncAssumptions : Assumptions := variantAssumptionsOf "ssync"

/-- The **default assumptions** of the family: the assumptions of the standard
variant `basic`, which the survey marks `standard`
(`data/problems/circle-formation.json`). -/
def defaultAssumptions : Assumptions := basicAssumptions

/-- The **ignored axes** of the family: it ignores none.  Every axis of the plane
model is either recorded by a variant of the family or fixed by the defaults above
(`data/problems/circle-formation.json`, `ignore_axes`). -/
def ignoredAxes : List String := []

/-- The assumption lists of the two variants of the family, as the survey records
them in `data/problems/circle-formation.json`. -/
def variantAssumptions : List Assumptions :=
  [Claims.circle_formation.assumptions_basic,
    Claims.circle_formation.assumptions_ssync]

/-- The assumptions of the variant `basic` are the ones the generated file
records for it, together with the level-0 value of every other axis. -/
theorem basicAssumptions_agrees_with_claims :
    ∀ p ∈ basicAssumptions,
      p ∈ Claims.circle_formation.assumptions_basic ∨ p ∈ planeDefaults := by
  intro p hp
  simp only [basicAssumptions, variantAssumptionsOf, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [Claims.circle_formation.assumptions_basic, planeDefaults, List.mem_cons]

/-- The assumptions of the variant `ssync` are the ones the generated file
records for it, together with the level-0 value of every other axis. -/
theorem ssyncAssumptions_agrees_with_claims :
    ∀ p ∈ ssyncAssumptions,
      p ∈ Claims.circle_formation.assumptions_ssync ∨ p ∈ planeDefaults := by
  intro p hp
  simp only [ssyncAssumptions, variantAssumptionsOf, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [Claims.circle_formation.assumptions_ssync, planeDefaults, List.mem_cons]

/-- **Every axis of the model has a value** in the assumptions of a variant of the
family: the ones the survey records keep their value, and the others take the
level-0 value of the axis. -/
theorem variantAssumptionsOf_has_every_axis (scheduler : String) :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ variantAssumptionsOf scheduler := by
  have hall : ∀ p ∈ planeDefaults, ∃ v, (p.1, v) ∈ variantAssumptionsOf scheduler := by
    intro p hp
    simp only [planeDefaults, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨"point", by simp [variantAssumptionsOf]⟩
    · exact ⟨"unlimited", by simp [variantAssumptionsOf]⟩
    · exact ⟨"transparent", by simp [variantAssumptionsOf]⟩
    · exact ⟨"none", by simp [variantAssumptionsOf]⟩
    · exact ⟨scheduler, by simp [variantAssumptionsOf]⟩
    · exact ⟨"oblivious", by simp [variantAssumptionsOf]⟩
    · exact ⟨"none", by simp [variantAssumptionsOf]⟩
    · exact ⟨"non-rigid", by simp [variantAssumptionsOf]⟩
    · exact ⟨"none", by simp [variantAssumptionsOf]⟩
    · exact ⟨"deterministic", by simp [variantAssumptionsOf]⟩
    · exact ⟨"anonymous", by simp [variantAssumptionsOf]⟩
  intro a ha
  simp only [planeAxes, List.mem_map] at ha
  obtain ⟨p, hp, hpa⟩ := ha
  obtain ⟨v, hv⟩ := hall p hp
  refine ⟨v, ?_⟩
  rw [← hpa]
  exact hv

/-- **Every axis of the model has a value** in the assumptions of the variant
`basic`. -/
theorem basicAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ basicAssumptions :=
  variantAssumptionsOf_has_every_axis "async"

/-- **Every axis of the model has a value** in the assumptions of the variant
`ssync`. -/
theorem ssyncAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ ssyncAssumptions :=
  variantAssumptionsOf_has_every_axis "ssync"

/-- The defaults agree with the assumptions the survey records for the standard
variant `basic`. -/
theorem defaultAssumptions_agrees :
    ("body", "point") ∈ Claims.circle_formation.assumptions_basic ∧
      ("visibility", "unlimited") ∈ Claims.circle_formation.assumptions_basic ∧
      ("opacity", "transparent") ∈ Claims.circle_formation.assumptions_basic ∧
      ("faults", "none") ∈ Claims.circle_formation.assumptions_basic ∧
      ("body", "point") ∈ defaultAssumptions ∧
      ("visibility", "unlimited") ∈ defaultAssumptions ∧
      ("opacity", "transparent") ∈ defaultAssumptions ∧
      ("faults", "none") ∈ defaultAssumptions ∧
      ("scheduler", "async") ∈ defaultAssumptions ∧
      ("memory", "oblivious") ∈ defaultAssumptions ∧
      ("frames", "none") ∈ defaultAssumptions ∧
      ("movement", "non-rigid") ∈ defaultAssumptions ∧
      ("multiplicity", "none") ∈ defaultAssumptions ∧
      ("algorithm", "deterministic") ∈ defaultAssumptions ∧
      ("ids", "anonymous") ∈ defaultAssumptions := by
  simp [defaultAssumptions, basicAssumptions, variantAssumptionsOf,
    Claims.circle_formation.assumptions_basic]

/-- The defaults contain every assumption the survey records for the standard
variant, and fix the axes the variant leaves out. -/
theorem defaultAssumptions_contains :
    ("body", "point") ∈ defaultAssumptions ∧
      ("scheduler", "async") ∈ defaultAssumptions ∧
      ("memory", "oblivious") ∈ defaultAssumptions ∧
      ("frames", "none") ∈ defaultAssumptions ∧
      ("movement", "non-rigid") ∈ defaultAssumptions ∧
      ("multiplicity", "none") ∈ defaultAssumptions ∧
      ("visibility", "unlimited") ∈ defaultAssumptions ∧
      ("opacity", "transparent") ∈ defaultAssumptions ∧
      ("faults", "none") ∈ defaultAssumptions ∧
      ("algorithm", "deterministic") ∈ defaultAssumptions ∧
      ("ids", "anonymous") ∈ defaultAssumptions := by
  simp [defaultAssumptions, basicAssumptions, variantAssumptionsOf]

/-- The family ignores no axis. -/
theorem ignoredAxes_empty : ignoredAxes = [] := rfl

/-- The default assumptions record nothing on the axes the family ignores. -/
theorem defaultAssumptions_no_ignored_axis :
    ∀ p ∈ defaultAssumptions, p.1 ∉ ignoredAxes := by
  intro p hp
  simp [ignoredAxes]

/-- The family has two variants. -/
theorem variantAssumptions_length : variantAssumptions.length = 2 := by
  simp [variantAssumptions]

/-! ## The trivial instances -/

/-- The configuration in which the robot `i` stands at the point of the **unit
circle** with the parameter `i`: `n` **distinct** points of the unit circle. -/
noncomputable def onUnitCircle : Config n := fun i => circlePoint (i.val : ℝ)

/-- **The robots of the trivial instance stand at distinct points**: the
stereographic projection is injective on the non-negative reals, and the
parameters of the robots are the natural numbers. -/
theorem onUnitCircle_injective : Function.Injective (onUnitCircle : Config n) := by
  intro i j hij
  have h1 : circlePoint (i.val : ℝ) = circlePoint (j.val : ℝ) := hij
  have h2 : (i.val : ℝ) = (j.val : ℝ) :=
    circlePoint_injective (by positivity) (by positivity) h1
  exact Fin.ext (by exact_mod_cast h2)

/-- The run in which the `n` robots stand on the unit circle and never move: the
**trivial instance** of the family. -/
noncomputable def stayOnCircle : ℕ → Config n := fun _ => onUnitCircle

/-- The run in which every robot walks one unit to the east in every round. -/
def eastRun : ℕ → Config n := fun t _ => !₂[(t : ℝ), 0]

/-- The run in which all the robots stand at one and the same point. -/
def allAtRun (p : P) : ℕ → Config n := fun _ _ => p

/-! ## Sanity: the goals can be met -/

/-- **The goal of the family is satisfiable**: the `n` robots that already stand at
distinct points of the unit circle form it and keep it. -/
theorem goal_satisfiable : Goal (stayOnCircle : ℕ → Config n) := by
  refine ⟨0, 0, 1, by norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    exact onUnitCircle_injective hij
  · intro i
    exact dist_circlePoint _
  · intro t _
    rfl

/-- **The goal of the variant `basic` is satisfiable**. -/
theorem goalBasic_satisfiable : GoalBasic (stayOnCircle : ℕ → Config n) :=
  goalBasic_iff.mpr goal_satisfiable

/-- **The goal of the variant `ssync` is satisfiable**. -/
theorem goalSsync_satisfiable : GoalSsync (stayOnCircle : ℕ → Config n) :=
  goalSsync_of_goal goal_satisfiable

/-- **The goal on one circle is satisfiable**: the `n` robots that already stand at
distinct points of the unit circle and never move meet it. -/
theorem goalOnCircle_satisfiable : GoalOnCircle (stayOnCircle : ℕ → Config n) :=
  goal_imp_goalOnCircle goal_satisfiable

/-- The run in which the robots **turn around the unit circle for ever**: in round
`t` the robot `i` stands at the point of the unit circle with the parameter
`i + t`.  The robots never stop, so the run does not meet the frozen goal, but
they stay at distinct points of one circle. -/
noncomputable def turnOnCircle : ℕ → Config n :=
  fun t i => circlePoint ((i.val : ℝ) + t)

/-- **The goal on one circle is met by robots that never stop**: the robots that
turn around the unit circle are, in every round, at distinct points of it. -/
theorem goalOnCircle_turnOnCircle : GoalOnCircle (turnOnCircle : ℕ → Config n) := by
  refine ⟨0, 0, 1, by norm_num, fun t _ => ⟨?_, fun i => dist_circlePoint _⟩⟩
  intro i j hij
  have h1 : circlePoint ((i.val : ℝ) + t) = circlePoint ((j.val : ℝ) + t) := hij
  have h2 : (i.val : ℝ) + t = (j.val : ℝ) + t :=
    circlePoint_injective (by positivity) (by positivity) h1
  have h3 : (i.val : ℝ) = j.val := by linarith
  exact Fin.ext (by exact_mod_cast h3)

/-- **The goal on one circle is strictly weaker than the frozen goal** when there
is a robot: the robots that turn around the unit circle meet the first and not the
second. -/
theorem turnOnCircle_not_goal {n : ℕ} (hn : 0 < n) :
    ¬ Goal (turnOnCircle : ℕ → Config n) := by
  rintro ⟨T, o, r, hr, hinj, hon, hstay⟩
  have h1 : turnOnCircle (T + 1) (⟨0, hn⟩ : Fin n) = turnOnCircle T (⟨0, hn⟩ : Fin n) := by
    rw [hstay (T + 1) (by omega)]
  have h2 : circlePoint (((0 : ℕ) : ℝ) + ((T + 1 : ℕ) : ℝ)) =
      circlePoint (((0 : ℕ) : ℝ) + ((T : ℕ) : ℝ)) := h1
  have h3 := circlePoint_injective (by positivity) (by positivity) h2
  push_cast at h3
  linarith

/-- **The goal of the family is satisfiable on any configuration that already is
on a circle**: the robots that stand at distinct points of one circle and never
move meet the goal. -/
theorem goal_satisfiable_of_isCircle {cfg : Config n} {o : P} {r : ℝ} (h : IsCircle cfg o r) :
    Goal (constRun cfg) := by
  obtain ⟨hr, hinj, hon⟩ := h
  exact ⟨0, o, r, hr, hinj, hon, fun t _ => rfl⟩

/-! ## Sanity: the goals are not met by every run -/

/-- **The goal of the family is not met by every run**: the robots that walk for
ever never settle on a circle. -/
theorem goal_not_trivial {n : ℕ} (hn : 0 < n) : ¬ Goal (eastRun : ℕ → Config n) := by
  rintro ⟨T, o, r, hr, hinj, hon, hstay⟩
  have h1 : eastRun (T + 1) = eastRun T := hstay (T + 1) (by omega)
  have h2 : (!₂[((T + 1 : ℕ) : ℝ), 0] : P) = !₂[((T : ℕ) : ℝ), 0] :=
    congrFun h1 (⟨0, hn⟩ : Fin n)
  have h3 : ((T + 1 : ℕ) : ℝ) = (T : ℕ) := firstCoord_eq h2
  have h4 : (T + 1 : ℕ) = T := by exact_mod_cast h3
  omega

/-- **The goal on one circle is not met by every run**: a robot that walks for ever
to the east does not stay on any circle, since three points of one line are never
at one distance from a point. -/
theorem goalOnCircle_not_trivial {n : ℕ} (hn : 0 < n) :
    ¬ GoalOnCircle (eastRun : ℕ → Config n) := by
  rintro ⟨T, o, r, hr, h⟩
  have hd : ∀ t : ℕ, T ≤ t → ((t : ℝ) - o 0) ^ 2 + (0 - o 1) ^ 2 = r ^ 2 := by
    intro t ht
    have h1 : dist (eastRun t (⟨0, hn⟩ : Fin n)) o = r := (h t ht).2 _
    have h2 : dist (eastRun t (⟨0, hn⟩ : Fin n)) o ^ 2 = r ^ 2 := by rw [h1]
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)] at h2
    simpa [eastRun, Fin.sum_univ_two, Real.dist_eq, sq_abs] using h2
  have e0 := hd T le_rfl
  have e1 := hd (T + 1) (by omega)
  have e2 := hd (T + 2) (by omega)
  push_cast at e0 e1 e2
  nlinarith [e0, e1, e2]

/-- **The goal on one circle is not met by the run in which all the robots stand at
one and the same point**. -/
theorem goalOnCircle_not_allAt {n : ℕ} (hn : 2 ≤ n) (p : P) :
    ¬ GoalOnCircle (allAtRun (n := n) p) := by
  rintro ⟨T, o, r, hr, h⟩
  have h1 : allAtRun p T (⟨0, by omega⟩ : Fin n) = allAtRun p T (⟨1, by omega⟩ : Fin n) := by
    simp [allAtRun]
  have h2 : (⟨0, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) := (h T le_rfl).1 h1
  have h' := congrArg Fin.val h2
  simp at h'

/-- **The goal of the variant `basic` is not met by every run**. -/
theorem goalBasic_not_trivial {n : ℕ} (hn : 0 < n) : ¬ GoalBasic (eastRun : ℕ → Config n) :=
  fun h => goal_not_trivial hn (goalBasic_iff.mp h)

/-- **The goal of the variant `ssync` is not met by every run**. -/
theorem goalSsync_not_trivial {n : ℕ} (hn : 0 < n) : ¬ GoalSsync (eastRun : ℕ → Config n) :=
  fun h => goalOnCircle_not_trivial hn (goalSsync_iff.mp h)

/-- **The robots that all stand at one and the same point never form a circle**:
a circle has `n` distinct points, and the robots stand at one point.  This is the
survey's own remark that two robots on one point can never be separated
([Flocchini2017Uniform]). -/
theorem goal_not_allAt {n : ℕ} (hn : 2 ≤ n) (p : P) : ¬ Goal (allAtRun (n := n) p) := by
  rintro ⟨T, o, r, hr, hinj, hon, hstay⟩
  have h1 : allAtRun p T (⟨0, by omega⟩ : Fin n) = allAtRun p T (⟨1, by omega⟩ : Fin n) := by
    simp [allAtRun]
  have h2 : (⟨0, by omega⟩ : Fin n) = (⟨1, by omega⟩ : Fin n) := hinj h1
  have hne : (⟨0, by omega⟩ : Fin n) ≠ (⟨1, by omega⟩ : Fin n) := by
    intro h
    have h' := congrArg Fin.val h
    simp at h'
  exact hne h2

/-- **The goal of the variant `basic` is not met by the run in which all the
robots stand at one and the same point**. -/
theorem goalBasic_not_allAt {n : ℕ} (hn : 2 ≤ n) (p : P) : ¬ GoalBasic (allAtRun (n := n) p) :=
  fun h => goal_not_allAt hn p (goalBasic_iff.mp h)

/-- **The goal of the variant `ssync` is not met by the run in which all the
robots stand at one and the same point**. -/
theorem goalSsync_not_allAt {n : ℕ} (hn : 2 ≤ n) (p : P) : ¬ GoalSsync (allAtRun (n := n) p) :=
  fun h => goalOnCircle_not_allAt hn p (goalSsync_iff.mp h)

end MobilityMatters.Survey.CircleFormation
