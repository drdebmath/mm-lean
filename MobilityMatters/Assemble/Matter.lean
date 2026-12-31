module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Async
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Matter.Activation
public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Matter.Atomic
public import MobilityMatters.Matter.PhysicalInvariant
public import MobilityMatters.Matter.LCM
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Matter
public import MobilityMatters.Survey.AlignmentAmoebots.Goal
public import MobilityMatters.Survey.BridgingAmoebots.Goal
public import MobilityMatters.Survey.CentralisedTransformations.Goal
public import MobilityMatters.Survey.EnergyDistributionAmoebots.Goal
public import MobilityMatters.Survey.LeaderElectionAmoebots.Goal
public import MobilityMatters.Survey.ScatteringAmoebots.Goal
public import MobilityMatters.Survey.ShapeFormationAmoebots.Goal
public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Assemble.Matter.Amoebot.Base
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Scheduler.Weak.Async
public import MobilityMatters.Assemble.Matter.Centralised.Base
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.AlignmentAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.CompressionAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.SeparationAmoebots

@[expose] public section

/-!
# The assembler of the model "programmable matter"

The survey's model `programmable-matter`
(`data/models/programmable-matter.json`) has six **axes** of its own --
`orientation`, `scheduler`, `memory`, `algorithm`, `shape` and `connectivity` --
and the families of the model add three **problem axes**: `mechanism`
(`centralised-transformations`), `space` (`hybrid-shape-formation`) and `movement`
(`leader-election-amoebots`).

Following `DESIGN.md` (layer 2), nobody writes the model of a variant by hand: this
file *assembles* it from the values of its axes.  The assembler is

```
assemble : MatterAxes → MatterGoal → Formalization.Model
```

* `MatterAxes` has one field per axis; the value of an axis is one of the
  inductive types below, whose constructors carry the ids the survey records
  (`none`, `chirality`, `direction`, `full`, `weak`, `strong`, `sequential`,
  `oblivious`, `constant`, `deterministic`, `randomized`, `holes`,
  `simply-connected`, `connected`, `may-disconnect`, `rotation`, `sliding`,
  `3d`, `2d`, `stationary`, `moving`);
* every value of an axis names a component that already exists in the repository
  -- `Matter.NoOrientation`, `Matter.CommonChirality`, `Matter.CommonDirection`,
  `Matter.FullOrientation`, `Matter.WeakScheduler`, `Matter.StrongScheduler`,
  `Matter.SequentialScheduler`, `Matter.ObliviousRule`,
  `Matter.ConstantMemoryRule`, `Matter.DeterministicRule`,
  `Matter.RandomizedRule`, `Matter.ConnectedShape`, `Matter.SimplyConnectedShape`,
  `Matter.StaysConnected`, `Matter.ConnectedAtEnds`, `Problems.RotationMove`,
  `Problems.RotationOrSlidingMove`, `Problems.FCCNode`, `Problems.triToFCC`,
  `Problems.Stationary` and `Problems.Moving` -- and the assembler *uses* those
  components; nothing is redefined here;
* `MatterGoal` packages the goal of the family with the measure the family is
  scored by.

## The assumptions of a variant

`axesToAssumptions` writes the assumptions of a variant down in the order and
with the omissions the survey uses.  The survey records the **memory** and the
**scheduler** of every variant of every amoebot family (`axis_order` puts them
first, and no variant omits them), the **movement** of every variant of the
leader-election family, and the own axis of the two families that ignore the six
axes of the model (`mechanism` and `space`); the other axes are written down
only when the variant departs from the level-0 value of the axis.

That rule reproduces the assumptions the survey records for **every** variant of
**every** family of the model -- the 29 variants of the twelve problems whose
model is `programmable-matter` -- and the four examples proved below are the
ones the generated file `Claims` records.

## The two engines

The families of the model are of two kinds.

* The **amoebot** families -- `alignment-amoebots`, `bridging-amoebots`,
  `coating-amoebots`, `compression-amoebots`, `convex-hull-amoebots`,
  `energy-distribution-amoebots`, `leader-election-amoebots`,
  `scattering-amoebots`, `separation-amoebots` and `shape-formation-amoebots` --
  are the **particles** of the triangular lattice of [Derakhshandeh2014Amoebot].
  Their model is the Look–Compute–Move system of `MobilityMatters/Matter/LCM.lean`
  (`Matter.amoebaSystem`), the engine of `MobilityMatters/Common/Round.lean`, and
  the schedulers of `MobilityMatters/Common/Schedule.lean`.
* The family `centralised-transformations` is the **centralised** model of
  [Michail2019Transformation]: the entities are **modules** on the square grid,
  and a central controller moves them.  It has a model of its own, built here
  from `Survey/CentralisedTransformations/Goal.lean`.
* The family `hybrid-shape-formation` is the **hybrid** model of [Gmyr2020Tile]:
  **tiles** moved by a finite-state agent.  Its specification is the one of the
  shape formation (`Specs.FormsShape`), and the model assembled here is the
  **planar** one: the face-centred cubic lattice has no engine yet.

## The three shapes the assembler fixes

The assembler used to fix three things in the wrong place.

* **The team was a property of the instance.**  An instance of an amoebot family
  carried the number `n` of its particles, and the algorithms had to match it.
  The number of particles is a **measure of the algorithm** -- the survey records
  it as the number of agents an algorithm uses, and it is `Model.agents` -- and
  the model says which instances an algorithm *admits* (`Model.admits`): the
  instances of its own team (`assemble.admits`).  A claim of the framework is
  therefore "there is **one** algorithm, with the team's measure, that meets the
  goal in **every** instance **it admits**", and not "for every instance there
  is an algorithm of the team of that instance": the algorithm does not change
  its team from one instance to the next.  The family
  `centralised-transformations` is the exception: there the *modules* are moved
  by one central controller, the plan is written for the instance it transforms,
  and every instance is admitted.
* **The fault budget was not a parameter of the variant.**  The budget -- the
  number of particles that may misbehave -- is a **parameter of the variant**,
  and it is read from the axes (`MatterAxes.faultBudget`), and not from the
  instance: the instance of an amoebot family carries no fault at all.  The
  amoebot model is **fault-free** -- the particles are correct, and the engine of
  `Common/Round.lean` has no fault mechanism -- so the budget of every variant
  is `0`, and no instance of it asks for a fault
  (`MatterAxes.faultFree_has_no_budget`).
* **The asynchronous semantics was not the one of the shared bridge.**  The
  **weak** value of the **scheduler** axis is the asynchronous one: "an
  activation's look, compute and move need not be atomic; concurrent
  activations may interfere" ([DAngelo2020Silent]; [Chalopin2026Stationary], §2).
  It used to place *no* constraint at all on the round schedule, so that the
  **frozen** execution -- the one in which nobody is ever activated -- was
  admitted, and every asynchronous obligation of the model was vacuous.  The
  semantics is now the one of the shared bridge (`MobilityMatters.Common.Async`):
  the run is the trace, at the round boundaries, of a **fair** asynchronous
  execution (`MatterAsync.holdsRun`), the *Move* of a particle applying the
  action it computed from its last snapshot, which may be **stale**.  The
  frozen execution is not admitted any more
  (`MatterAsync.frozen_not_admitted`), and the round-based executions are
  special cases of the asynchronous model (`MatterAsync.holdsRun_of_fair`,
  `Scheduler.strong_is_async`, `Scheduler.sequential_is_async`).

## What is proved here

* the assembled model carries the assumptions of the variant
  (`assemble_assumptions`);
* the assumptions of four example variants are the ones the survey records
  (`axesToAssumptions_deterministic_chirality`,
  `axesToAssumptions_shape_formation_universal`,
  `axesToAssumptions_centralised_sliding`,
  `axesToAssumptions_scattering_silbot`);
* the **model is not vacuous**: the trivial instance of the leader election is
  solved by the trivial program (`assemble_solves_the_trivial_instance`), and the
  goal is *not* met by every program: two particles that all claim the
  leadership elect no leader (`assemble_goal_fails_for_two_leaders`);
* the **three shapes the assembler fixes**, and the theorems that rule out their
  opposites:
  - the **team is a measure of the algorithm**: the instances the algorithm
    admits are the instances of its own team
    (`amoebaModel_admits_the_instances_of_its_own_team`), there is an instance
    at every size the family admits
    (`amoebaModel_has_an_instance_at_every_admissible_size`), and the model
    admits an algorithm of every team
    (`amoebaModel_admits_an_algorithm_of_every_team`);
  - the **fault budget is a parameter of the variant**: it is read from the axes
    of the variant, a fault-free variant has budget `0`, and the instance asks
    for no fault (`MatterAxes.faultFree_has_no_budget`,
    `MatterEnv_reads_the_budget_from_the_axes`);
  - the **asynchronous semantics** is the one of the shared bridge: an
    asynchronous execution in which every particle acts exists
    (`matterAsync_execution_exists`), a run that satisfies it exists
    (`matterAsync_run_exists`), and the frozen execution is not admitted
    (`MatterAsync.frozen_not_admitted`);
* **reachability and correctness** are separate: `MatterGoal.holds` asks for a
  successful allowed initialized execution; `MatterGoal.solves` requires a
  nonempty allowed execution class and success on every such execution. Initial
  shape and physical validity are enforced by admission; movement and
  connectivity are correctness postconditions;
* the **inclusions between the values of the axes**: the sequential scheduler is
  the strong one, which is the weak one (`Scheduler.sequential_is_strong`,
  `Scheduler.strong_is_weak`); the strong and the sequential ones are the
  asynchronous one (`Scheduler.strong_is_async`,
  `Scheduler.sequential_is_async`); a common direction together with a common
  chirality is a full common orientation (`Orientation.direction_and_chirality`);
  a hole-free shape is a connected one (`Shape.simplyConnected_is_holes`); a
  system that stays connected is connected at the two ends
  (`Connectivity.connected_is_mayDisconnect`); an **oblivious** rule is a
  **constant-memory** one (`Memory.oblivious_is_constant`); a **deterministic**
  rule is a **randomised** one (`Randomness.deterministic_is_randomized`); a
  rotation is a rotation and a sliding (`Mechanism.rotation_is_sliding`).

## The axes that are not assembled yet

Every axis below is *recorded* -- it has a field, an id and a place in the
assumptions list -- but some of its values are not yet turned into a restriction
of the model.  Each such case says why.

* the **local communication** of the amoebot model: a particle "reads and writes
  one flag per incident edge" ([Derakhshandeh2014Amoebot], §2), but the view of
  `Matter.amoebaSystem` carries no state of the neighbours, and the engine of
  `Common/Round.lean` lets a particle change only *its own* state.  The
  `constant` value of the **memory** axis therefore constrains the *program* --
  its shape is `Matter.ConstantMemoryRule` -- and not the view; the realisation
  belongs to the domain layer (`MobilityMatters/Matter/LCM.lean`).
* the **randomness** of the **algorithm** axis: the Look–Compute–Move engine is
  deterministic and has no coin to flip, so the guarantees of
  [Derakhshandeh2015Leader] and [Daymude2017Improved] ("in expectation", "with
  high probability") have no semantics yet.  The value is recorded, and the
  deterministic rule is the randomised one that ignores the coin.
* the **weak** value of the **scheduler** axis: the engine is round based, and a
  round is atomic by construction, so the weak value places *no* constraint on
  the round schedule itself -- the weaker assumption.  Its semantics is a
  condition on the **run**, and not on the round schedule alone: the run is the
  trace of a **fair** asynchronous execution (`MatterAsync.holdsRun`), which is
  what rules out the frozen execution.  The activation-based reading of the axis
  is `Matter.WeakScheduler`.
* the **3d** value of the **space** axis: the face-centred cubic lattice has no
  Look–Compute–Move engine, so the model assembled for the hybrid family is the
  **planar** one, the triangular lattice embedded in the fcc lattice
  (`Problems.triToFCC`).

[Derakhshandeh2014Amoebot]: https://doi.org/10.1145/2612669.2612712
[Derakhshandeh2015Leader]: https://arxiv.org/abs/1503.07991
[Daymude2017Improved]: https://arxiv.org/abs/1701.03616
[Michail2019Transformation]: https://doi.org/10.1007/s00450-018-0647-5
[Gmyr2020Tile]: https://arxiv.org/abs/1804.09102
-/

namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The axes of the model -/

-- assembles: orientation
-- atlas: programmable-matter/orientation/none
-- atlas: programmable-matter/orientation/chirality
-- atlas: programmable-matter/orientation/direction
-- atlas: programmable-matter/orientation/full
/-- The condition the **local orientations** of the particles satisfy, for a value
of the orientation axis.  The four values are the four conditions of
`MobilityMatters/Matter/Amoebots.lean`; the assembler only names them. -/
def Orientation.holds {ι : Type*} (o : Orientation) (adv : ι → LocalOrientation) : Prop :=
  match o with
  | .none => NoOrientation adv
  | .chirality => CommonChirality adv
  | .direction => CommonDirection adv
  | .full => FullOrientation adv

-- assembles: scheduler
-- atlas: programmable-matter/scheduler/weak
-- atlas: programmable-matter/scheduler/strong
-- atlas: programmable-matter/scheduler/sequential
/-- The condition the **run of activations** satisfies, for a value of the
scheduler axis: the three conditions of `MobilityMatters/Matter/Amoebots.lean`.
The run of activations is the reading of the axis of [Derakhshandeh2015Leader],
§2 ("only one particle can be active at a time"). -/
def Scheduler.run {ι : Type*} (s : Scheduler) (r : Run ι) : Prop :=
  match s with
  | .weak => WeakScheduler r
  | .strong => StrongScheduler r
  | .sequential => SequentialScheduler r

/-- The **activation-event schedule** for the atomic values of the scheduler
axis. One engine step represents one completed atomic activation, not an SSYNC
batch: both strong and sequential schedules select one particle fairly. Every
fair particle event word is represented (`Scheduler.strong_of_fair_run`), and
every such schedule has an atomic activation-run witness
(`Scheduler.strong_has_atomic_run`). These facts do not equate event counts with
parallel rounds, epochs or elapsed time. Weak scheduling is constrained separately
by `Scheduler.holdsRun`. -/
def Scheduler.schedule {ι : Type*} (s : Scheduler) (σ : RoundSchedule ι) : Prop :=
  match s with
  | .weak => True
  | .strong => IsSequential σ
  | .sequential => IsSequential σ

/-- A batch containing two distinct particles is not one atomic activation event.
This rules out the same-snapshot collision mechanism of multi-particle rounds. -/
theorem Scheduler.strong_rejects_batch {ι : Type*} {σ : RoundSchedule ι}
    {t : ℕ} {i j : ι} (hij : i ≠ j) (hi : i ∈ σ t) (hj : j ∈ σ t) :
    ¬ Scheduler.schedule .strong σ := by
  intro h
  obtain ⟨a, ha⟩ := h.1 t
  rw [ha] at hi hj
  exact hij (hi.trans hj.symm)

/-- A fair particle event word is an allowed strong activation-event schedule.
Only the particle sequence is represented; physical interval lengths are not
used to measure complexity. -/
theorem Scheduler.strong_of_fair_run {ι : Type*} {r : Run ι}
    (hr : r.Fair) : Scheduler.schedule .strong (scheduleOfRun r) :=
  scheduleOfRun_sequential_of_fair hr

/-- Every strong activation-event schedule has a fair atomic timed witness whose
particle event word recovers exactly the original schedule. -/
theorem Scheduler.strong_has_atomic_run {ι : Type*} {σ : RoundSchedule ι}
    (hσ : Scheduler.schedule .strong σ) :
    ∃ r : Run ι, StrongScheduler r ∧ scheduleOfRun r = σ :=
  ⟨atomicRun σ hσ, atomicRun_strong hσ, scheduleOfRun_atomicRun hσ⟩

/-- The **scheduler** constraint on a run: the run satisfies the predicate of the
value of the axis.  The **weak** value -- the asynchronous one -- is the
exception: its semantics is a condition on the run (`MatterAsync.holdsRun`), and
not on the round schedule alone. -/
def Scheduler.holdsRun (s : Scheduler) {n : ℕ} {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  match s with
  | .weak => MatterAsync.holdsRun e
  | .strong => Scheduler.schedule .strong e.sched
  | .sequential => Scheduler.schedule .sequential e.sched

-- assembles: activation
-- atlas: scattering-amoebots/activation/adversarial
-- atlas: scattering-amoebots/activation/event-driven
/-- The condition the **run** satisfies, for a value of the activation axis and the value of
the scheduler axis.

* `adversarial`: the condition of the scheduler axis (`Scheduler.holdsRun`), unchanged;
* `eventDriven`: the run is **event-driven** (`Matter.EventDrivenAsync` for the weak
  scheduler, whose operations stay non-atomic; `Matter.EventDrivenRounds` together
  with at most one active particle per event for both atomic scheduler values).  The usual fairness of the scheduler (every particle is activated infinitely often)
  is replaced by the fairness of event-driven activation: an awake particle is activated later,
  and a contracted particle with no neighbour is never activated. -/
def Activation.holdsRun (a : Activation) (s : Scheduler) {n : ℕ} {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg) :
    Prop :=
  match a with
  | .adversarial => Scheduler.holdsRun s e
  | .eventDriven =>
    match s with
    | .weak => EventDrivenAsync e
    | .strong => EventDrivenRounds e.sched (fun t i => (e.conf t i).1.1) ∧
        ∀ t i j, i ∈ e.sched t → j ∈ e.sched t → i = j
    | .sequential => EventDrivenRounds e.sched (fun t i => (e.conf t i).1.1) ∧
        ∀ t i j, i ∈ e.sched t → j ∈ e.sched t → i = j

/-- Atomic scheduler values activate at most one particle in an event step.
Event-driven schedules may have empty steps when every particle is dormant. -/
theorem Activation.holdsRun_atMostOne (a : Activation) (s : Scheduler)
    {n : ℕ} {S : Type*} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg)
    (hs : s = .strong ∨ s = .sequential) (he : Activation.holdsRun a s e) :
    ∀ t, Set.Subsingleton (e.sched t) := by
  have single : IsSequential e.sched → ∀ t, Set.Subsingleton (e.sched t) := by
    intro h t i hi j hj
    obtain ⟨b, hb⟩ := h.1 t
    rw [hb] at hi hj
    exact hi.trans hj.symm
  rcases hs with rfl | rfl
  · cases a with
    | adversarial => exact single he
    | eventDriven => exact fun t i hi j hj => he.2 t i j hi hj
  · cases a with
    | adversarial => exact single he
    | eventDriven => exact fun t i hi j hj => he.2 t i j hi hj

/-- **Adversarial activation changes nothing**: the run condition is the one of the scheduler
axis. -/
theorem Activation.holdsRun_adversarial (s : Scheduler) {n : ℕ} {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg) :
    Activation.holdsRun .adversarial s e ↔ Scheduler.holdsRun s e :=
  Iff.rfl

/-- **The strong scheduler is a special case of the asynchronous one**: a run
whose activation-event schedule selects one particle fairly is the trace of a
fair asynchronous execution. This inclusion does not establish coverage of all
weak asynchronous source executions. -/
theorem Scheduler.strong_is_async {n : ℕ} (hn : 0 < n) {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg)
    (h : Scheduler.schedule .strong e.sched) : Scheduler.holdsRun .weak e := by
  exact MatterAsync.holdsRun_of_fair hn e h.2

/-- **The sequential scheduler is a special case of the asynchronous one**: a run
whose round schedule is sequential is the trace of a fair asynchronous
execution. -/
theorem Scheduler.sequential_is_async {n : ℕ} (hn : 0 < n) {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg)
    (h : Scheduler.schedule .sequential e.sched) : Scheduler.holdsRun .weak e := by
  exact MatterAsync.holdsRun_of_fair hn e h.2

-- assembles: memory
-- atlas: programmable-matter/memory/oblivious
-- atlas: programmable-matter/memory/constant
/-- The **rule** of a value of the memory axis: the program of the particles.
Under the `oblivious` value the action is a function of the view alone
(`Matter.ObliviousRule`); under the `constant` value the particle carries a
finite set of states and reads and writes one flag per incident edge
(`Matter.ConstantMemoryRule`). -/
def Memory.rule (m : Memory) (View Act Q : Type) [Fintype Q] : Type :=
  match m with
  | .oblivious => ObliviousRule View Act
  | .constant => ConstantMemoryRule View Act Q

-- assembles: algorithm
-- atlas: programmable-matter/algorithm/deterministic
-- atlas: programmable-matter/algorithm/randomized
/-- The **rule** of a value of the algorithm axis: the program of the particles.
The deterministic rule is a function of the input, the randomised one a function
of the input and of a fair coin (`Matter.DeterministicRule`,
`Matter.RandomizedRule`). -/
def Randomness.rule (r : Randomness) (I O : Type) : Type :=
  match r with
  | .deterministic => DeterministicRule I O
  | .randomized => RandomizedRule I O

-- assembles: shape
-- atlas: programmable-matter/shape/holes
-- atlas: programmable-matter/shape/simply-connected
/-- The condition the **initial configuration** satisfies, for a value of the
shape axis. -/
def Shape.holds (s : Shape) (S : Set Node) : Prop :=
  match s with
  | .holes => ConnectedShape S
  | .simplyConnected => SimplyConnectedShape S
  | .any => True

-- assembles: connectivity
-- atlas: programmable-matter/connectivity/connected
-- atlas: programmable-matter/connectivity/may-disconnect
/-- The condition the **configurations** of the run satisfy, for a value of the
connectivity axis. -/
def Connectivity.holds (c : Connectivity) (T : ℕ) (S : ℕ → Set Node) : Prop :=
  match c with
  | .connected => StaysConnected S
  | .mayDisconnect => ConnectedAtEnds T S
  | .free => True

-- assembles: mechanism
-- atlas: centralised-transformations/mechanism/rotation
-- atlas: centralised-transformations/mechanism/sliding
/-- The **move relation** of a value of the mechanism axis: the two relations of
`MobilityMatters/Problems/Other.lean`. -/
def Mechanism.move (m : Mechanism) : Set (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → Prop :=
  match m with
  | .rotation => RotationMove
  | .sliding => RotationOrSlidingMove

-- assembles: space
-- atlas: hybrid-shape-formation/space/3d
-- atlas: hybrid-shape-formation/space/2d
/-- The **nodes** of the space: the face-centred cubic lattice for the `3d`
value, and the triangular lattice embedded in it for the `2d` one. -/
def Space.nodes (s : Space) : Set (ℤ × ℤ × ℤ) :=
  match s with
  | .threeD => {x | FCCNode x}
  | .twoD => {triToFCC x | x : ℤ × ℤ}

-- assembles: movement
-- atlas: leader-election-amoebots/movement/stationary
-- atlas: leader-election-amoebots/movement/moving
/-- The condition the **shapes** of the particles satisfy, for a value of the
movement axis: the two conditions of `MobilityMatters/Problems/Other.lean`. -/
def Movement.holds {ι N : Type*} (m : Movement) (occ : ℕ → ι → N) : Prop :=
  match m with
  | .stationary => Stationary occ
  | .moving => Moving occ

/-- A program is **admissible** for the axes when it respects the **memory**
axis: under the `oblivious` value the particle is **state-blind** -- it carries
no persistent memory and reads no flag of its neighbours
([DAngelo2020Silent]) -- and under the `constant` value it carries a constant
number of states and reads and writes one flag per incident edge
([Derakhshandeh2014Amoebot], §2).

A program is written for a **team** of particles, and the team is not empty:
`0 < p.particles`.  This is what makes the instances the algorithm admits --
the instances of its own team -- instances that have at least one particle. -/
def MatterProgram.Admissible {k q : ℕ} (axes : MatterAxes) (p : MatterProgram k q) : Prop :=
  match axes.memory with
  | .oblivious =>
      0 < p.particles ∧ k ≤ 1 ∧
        ∀ v s m, (p.compute v s m).1 = (p.compute v p.init (fun _ => none)).1
  | .constant => 0 < p.particles

/-! ## The environment of an execution -/

/-- An **algorithm** of a family of programmable matter: the program the
particles run, with the number of states and the number of orientations it uses.
The number of states is the constant memory of the model, and the number of
orientations is the number of colours of the alignment family ([Kedia2022Alignment],
§3). -/
abbrev MatterAlgorithm (axes : MatterAxes) : Type :=
  Σ k q : ℕ, { p : MatterProgram k q // p.Admissible axes }

/-- The **environment** of an execution: the conditions the axes put on it.

* the **scheduler** axis constrains the run: the round schedule for the strong
  and the sequential values, and the asynchronous semantics for the weak one;
  the **activation** axis refines it (`Activation.holdsRun`): `adversarial` is the
  scheduler's condition, `eventDriven` replaces its fairness by event-driven fairness;
* the **fault** budget of the variant constrains the run: it is `0`, so the run
  is fault-free;
* the **orientation** axis constrains the local orientation the adversary gives
  to every particle in every round.

Connectivity is a correctness condition on the resulting execution, not an
environment filter: a disconnected run remains an allowed run and witnesses
failure of a program that promised connectivity. -/
def MatterEnv (axes : MatterAxes) (_T : ℕ) {n : ℕ} {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (e : Execution (amoebaSystem (Fin n)) alg) : Prop :=
  Activation.holdsRun axes.activation axes.scheduler e ∧
    MatterFaults.holdsRun axes.faultBudget e ∧
    (∀ t, Orientation.holds axes.orientation (e.adv t))

/-! ## The tasks of the families -/

/-- The **task** of a family, read on an execution of the amoebot system.  The
goal of every family is the one of `Survey/<Family>/Goal.lean`, or the
specification of `MobilityMatters/Specs/Matter.lean`; the two stochastic
families are read in their deterministic form. -/
def MatterTask (family : MatterFamily) {k q : ℕ} (p : MatterProgram k q)
    (w : MatterInstance) (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) : Prop :=
  match family with
  | .alignment => AlignmentTask w e
  | .bridging => Survey.BridgingAmoebots.ExecBridgeGoal e w.site₁ w.site₂
  | .coating => Specs.Coats w.object (fun t => occupiedNodes (fun i => (e.conf t i).1.1))
  | .compression => CompressionTask w e
  | .convexHull =>
      Specs.FormsConvexHull w.object (fun t => occupiedNodes (fun i => (e.conf t i).1.1))
  | .energyDistribution =>
      Survey.EnergyDistributionAmoebots.ExecGoal e (↑w.sources) w.cost
        (fun _ s => p.battery s) (fun t i => p.harvest (e.conf t i).2)
  | .hybridShapeFormation =>
      Specs.FormsShape (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) w.target
  | .leaderElection => Survey.LeaderElectionAmoebots.ExecutionGoal e p.leader
  | .scattering => Survey.ScatteringAmoebots.ExecGoal e
  | .separation => SeparationTask w e
  | .shapeFormation => Survey.ShapeFormationAmoebots.ExecGoal e w.target
  | -- the family `centralised-transformations` has a model of its own (the
    -- modules of the square grid, moved by a central controller), so this branch
    -- is never reached by the assembler
    .centralisedTransformations => True

/-! ## Reachability and universal correctness -/

/-- **Successful-run reachability** for a family of programmable matter: some
allowed initialized run satisfies the family task and the movement rule. The
instance's initial shape is checked separately by `amoebaModel.admits`. -/
def MatterGoal.holds (axes : MatterAxes) (goal : MatterGoal) {k q : ℕ}
    (p : MatterProgram k q) (w : MatterInstance) : Prop :=
  ∃ (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)),
    e.conf 0 = initialConfiguration (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)
      (fun i => w.init i) ∧
    MatterEnv axes p.bound e ∧
    Shape.holds axes.shape (w.occupied) ∧
    Connectivity.holds axes.connectivity p.bound
      (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) ∧
    Movement.holds axes.movement (fun t i => (e.conf t i).1.1) ∧
    MatterTask goal.family p w e

/-- An initialized run allowed by the activation, fault and orientation axes.
Connectivity and movement are correctness conditions, not environment
hypotheses: every such run must satisfy them. -/
def MatterGoal.runAdmissible (axes : MatterAxes) {k q : ℕ}
    (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) : Prop :=
  e.conf 0 = initialConfiguration (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)
      (fun i => w.init i) ∧ MatterEnv axes p.bound e

/-- Physical legality is derived from valid initialization and atomic event
transitions. It is not a filter that discards an otherwise allowed execution.
This concerns the existing occupancy engine; paired handover and communication
still require their source-specific transition interfaces. -/
theorem MatterGoal.runAdmissible_physicallyValid (axes : MatterAxes)
    {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (hs : axes.scheduler = .strong ∨ axes.scheduler = .sequential)
    (hw : w.PhysicallyValid) (he : MatterGoal.runAdmissible axes p w e) :
    ∀ t, (∀ i, ((e.conf t i).1.1).WellFormed) ∧
      Exclusive (fun i => (e.conf t i).1.1) := by
  have hpositions : (fun i => (e.conf 0 i).1.1) = w.init := by
    funext i
    rw [he.1]
    rfl
  apply Matter.Execution.physicallyValid_of_atMostOne (p.toAlgorithm w.n) (e := e)
    (Activation.holdsRun_atMostOne axes.activation axes.scheduler e hs he.2.1)
  · simpa only [← hpositions] using hw.1
  · simpa only [← hpositions] using hw.2

/-- Universal correctness for programmable matter. A solver has at least one
allowed initialized execution, and every allowed initialized execution obeys
the movement rule and achieves the family task. -/
def MatterGoal.solves (axes : MatterAxes) (goal : MatterGoal) {k q : ℕ}
    (p : MatterProgram k q) (w : MatterInstance) : Prop :=
  (∃ e, MatterGoal.runAdmissible axes p w e) ∧
    ∀ e, MatterGoal.runAdmissible axes p w e →
      Connectivity.holds axes.connectivity p.bound
        (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) ∧
      Movement.holds axes.movement (fun t i => (e.conf t i).1.1) ∧
        MatterTask goal.family p w e

/-- A universally correct solver supplies a successful run whenever the
instance satisfies the shape condition. -/
theorem MatterGoal.solves_implies_holds (axes : MatterAxes) (goal : MatterGoal)
    {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (hsolve : MatterGoal.solves axes goal p w)
    (hshape : Shape.holds axes.shape w.occupied) :
    MatterGoal.holds axes goal p w := by
  obtain ⟨e, he⟩ := hsolve.1
  obtain ⟨hconn, hmovement, htask⟩ := hsolve.2 e he
  exact ⟨e, he.1, he.2, hshape, hconn, hmovement, htask⟩

/-! ## Measured amoebot time

An engine step of an atomic scheduler is one particle activation, not a survey
round. An epoch contains an activation of every particle. The predicates below
use the engine's current deterministic readings, not the unavailable stationary
distributions or a real-time asynchronous scheduler.
-/

/-- The family condition with its success witness fixed at `T`. For the four
reach-once tasks it is a single configuration; for the remaining tasks it keeps
the same outcome forever. Energy uses the suffix of its existing safety and
liveness specification; it does not measure the paper's stressed-particle delay. -/
def MatterTaskAt (family : MatterFamily) {k q : ℕ} (p : MatterProgram k q)
    (w : MatterInstance) (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (T : ℕ) : Prop := by
  classical
  exact match family with
    | .alignment => ∃ o, (1 - w.δ) * w.n ≤ spinCount w e T o
    | .bridging => ∀ t ≥ T, Survey.BridgingAmoebots.IsBridge w.site₁ w.site₂
      (Survey.BridgingAmoebots.amoebaConfig e t)
    | .coating => ∃ ℓ, (∀ x i, 1 ≤ i → i ≤ ℓ → Specs.InLayer w.object i x →
      x ∈ occupiedNodes (fun i => (e.conf T i).1.1)) ∧
      ∀ x ∈ occupiedNodes (fun i => (e.conf T i).1.1), ∃ i,
        1 ≤ i ∧ i ≤ ℓ + 1 ∧ Specs.InLayer w.object i x
    | .compression => (Specs.perimeter (configOf e T) : ℝ) ≤
      w.α * (Specs.minPerimeter (configOf e T).card : ℝ)
    | .convexHull => occupiedNodes (fun i => (e.conf T i).1.1) = Specs.oDeltaHullNodes w.object ∧
      ∀ t ≥ T, occupiedNodes (fun i => (e.conf t i).1.1) =
        occupiedNodes (fun i => (e.conf T i).1.1)
    | .energyDistribution =>
      (∀ t ≥ T, ∀ i, i ∈ e.sched t → w.cost ≤ p.battery (e.conf t i).2) ∧
      (∀ t ≥ T, ∀ i, i ∉ (↑w.sources : Set (Fin w.n)) → p.harvest (e.conf t i).2 = 0) ∧
      (∀ t ≥ T, ∑ i, p.battery (e.conf (t + 1) i).2 +
        w.cost * (Finset.univ.filter (fun i => i ∈ e.sched t)).card ≤
        ∑ i, p.battery (e.conf t i).2 + ∑ i, p.harvest (e.conf t i).2) ∧
      ∀ i t, T ≤ t → ∃ t' ≥ t, i ∈ e.sched t'
    | .hybridShapeFormation | .shapeFormation =>
      Specs.IsTranslateOf (occupiedNodes (fun i => (e.conf T i).1.1)) w.target ∧
      ∀ t ≥ T, occupiedNodes (fun i => (e.conf t i).1.1) =
        occupiedNodes (fun i => (e.conf T i).1.1)
    | .leaderElection => ∃ a, ∀ t ≥ T, ∀ i, p.leader (e.conf t i).2 ↔ i = a
    | .scattering =>
      (∀ x ∈ occupiedNodes (fun i => (e.conf T i).1.1),
        ∀ y ∈ occupiedNodes (fun i => (e.conf T i).1.1), ¬ lattice.Adj x y) ∧
      ∀ t ≥ T, occupiedNodes (fun i => (e.conf t i).1.1) =
        occupiedNodes (fun i => (e.conf T i).1.1)
    | .separation => (Specs.perimeter (configOf e T) : ℝ) ≤
      w.α * (Specs.minPerimeter (configOf e T).card : ℝ) ∧
      Specs.heteroPairs (configOf e T) (nodeColour w e T) ≤ w.h
    | .centralisedTransformations => True

/-- A success has occurred by the given engine step. -/
def MatterDoneBy (family : MatterFamily) {k q : ℕ} (p : MatterProgram k q)
    (w : MatterInstance) (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (T : ℕ) : Prop := ∃ t ≤ T, MatterTaskAt family p w e t

/-- Every admitted run exists, succeeds, and has succeeded by every endpoint of
`m` epochs. The explicit success condition also covers event-driven executions
whose sleeping particles need never be activated again. -/
def MatterTimeBound (axes : MatterAxes) (goal : MatterGoal) {k q : ℕ}
    (p : MatterProgram k q) (w : MatterInstance) (m : ℕ) : Prop :=
  (∃ e, MatterGoal.runAdmissible axes p w e) ∧
  ∀ e, MatterGoal.runAdmissible axes p w e →
    (∃ T, MatterDoneBy goal.family p w e T) ∧
    ∀ T, MatterEpochs e.sched m 0 T → MatterDoneBy goal.family p w e T

/-- The least uniform epoch bound, with zero outside the admitted domain or when
there is no bound. `timeBounded` distinguishes the latter case. -/
noncomputable def matterTime (axes : MatterAxes) (goal : MatterGoal) {k q : ℕ}
    (p : MatterProgram k q) (w : MatterInstance) : ℕ := by
  classical
  exact if w.n = p.particles ∧ Shape.holds axes.shape w.occupied ∧ w.PhysicallyValid then
    if h : ∃ m, MatterTimeBound axes goal p w m then Nat.find h else 0
  else 0

theorem matterTime_le {axes : MatterAxes} {goal : MatterGoal} {k q : ℕ}
    {p : MatterProgram k q} {w : MatterInstance} {m : ℕ}
    (h : MatterTimeBound axes goal p w m) : matterTime axes goal p w ≤ m := by
  classical
  unfold matterTime
  split_ifs with ha hb
  · exact Nat.find_min' hb h
  · omega
  · omega

/-- The number of **moves** in the round `t` of a run (the reference engine's copy of
`Amoebot.roundMoves`, task 113): the particles whose occupied nodes change from `t` to `t + 1`, so
an expansion and a contraction each count once and a handover twice ([DiLuna2020Shape], §2). -/
noncomputable def matterRoundMoves {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    ((e.conf (t + 1) i).1.1).occupied ≠ ((e.conf t i).1.1).occupied).card

/-- The number of moves in the first `T` rounds of a run (`Amoebot.movesUpTo`). -/
noncomputable def matterMovesUpTo {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    (e : Execution (amoebaSystem (Fin n)) alg) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, matterRoundMoves e t

/-- Every admitted run exists and makes at most `m` moves in all (`Amoebot.Readings.MoveBound`). -/
def MatterMoveBound (axes : MatterAxes) {k q : ℕ}
    (p : MatterProgram k q) (w : MatterInstance) (m : ℕ) : Prop :=
  (∃ e, MatterGoal.runAdmissible axes p w e) ∧
  ∀ e, MatterGoal.runAdmissible axes p w e → ∀ T, matterMovesUpTo e T ≤ m

/-- The least uniform move bound, with zero outside the admitted domain or when there is no
bound (`Amoebot.Readings.moves`). -/
noncomputable def matterMoves (axes : MatterAxes) {k q : ℕ}
    (p : MatterProgram k q) (w : MatterInstance) : ℕ := by
  classical
  exact if w.n = p.particles ∧ Shape.holds axes.shape w.occupied ∧ w.PhysicallyValid then
    if h : ∃ m, MatterMoveBound axes p w m then Nat.find h else 0
  else 0

/-- The **goal** of the family `centralised-transformations`: the shape of the
plan transforms the start shape of the instance into a placement of its target shape
(a translation and a quarter turn, `RunGoalPlaced`, hub task 178), one module
moving at each step ([Michail2019Transformation], §2). -/
def CentralGoal (axes : MatterAxes) (plan : CentralPlan)
    (w : Survey.CentralisedTransformations.Instance) : Prop :=
  Survey.CentralisedTransformations.RunGoalPlaced (Mechanism.move axes.mechanism)
    plan.shapes w.start w.target

/-- A sequential transformation reaches the target within `m` actual moves. -/
def CentralTimeBound (axes : MatterAxes) (plan : CentralPlan)
    (w : Survey.CentralisedTransformations.Instance) (m : ℕ) : Prop :=
  plan.shapes 0 = w.start ∧ ∃ T ≤ m, Survey.CentralisedTransformations.Placed w.target (plan.shapes T) ∧
    ∀ t < T, ∃ p p', Mechanism.move axes.mechanism (plan.shapes t) p p' ∧
      plan.shapes (t + 1) = insert p' (plan.shapes t \ {p})

/-- Least number of sequential moves to the target, or zero if no bound exists. -/
noncomputable def centralTime (axes : MatterAxes) (plan : CentralPlan)
    (w : Survey.CentralisedTransformations.Instance) : ℕ := by
  classical
  exact if h : ∃ m, CentralTimeBound axes plan w m then Nat.find h else 0

/-! ## The assembler -/

/-- The **model of the amoebot families**: the particles of the triangular
lattice.

The **time** is the least uniform number of completed activation epochs by which
every allowed run has reached its family condition; `timeBounded` asserts that
such a bound exists. The survey bounds remain preconditions of obligations.
The **moves** (task 113) are the least uniform bound on the expansions and
contractions over every allowed run (`matterMoves`).

The **number of agents** is the number of particles the program is written for
(`MatterProgram.particles`): the team is a **measure of the algorithm**, and not
a property of the instance. Admission also checks the initial shape axis and
the physical initial-shape predicate `MatterInstance.PhysicallyValid`. A claim
of the framework is therefore "there is **one** algorithm, with the team's
measure, that meets the goal in **every** instance **it admits**", and not "for
every instance there is an algorithm of the team of that instance". -/
noncomputable def amoebaModel (axes : MatterAxes) (goal : MatterGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := MatterInstance
  Algo := MatterAlgorithm axes
  goal alg w := MatterGoal.holds axes goal alg.2.2.1 w
  Solves alg w := MatterGoal.solves axes goal alg.2.2.1 w
  team w := w.n
  size w := w.config.card
  edges _ := 0
  degree _ := 6
  agents alg := alg.2.2.1.particles
  teamAt _ w := w.n
  colours alg := alg.2.1
  bits alg _ := bits (S := Fin alg.1)
  time alg w := matterTime axes goal alg.2.2.1 w
  timeBounded alg w := ∃ m, MatterTimeBound axes goal alg.2.2.1 w m
  -- the instances the algorithm admits are the instances of its own team: an
  -- algorithm of the team `k` is built for the configurations that have `k`
  -- particles, and the claim of the framework is about those
  admits alg w := w.n = alg.2.2.1.particles ∧
    Shape.holds axes.shape w.occupied ∧ w.PhysicallyValid
  moves alg w := matterMoves axes alg.2.2.1 w
  movesBounded alg w := ∃ m, MatterMoveBound axes alg.2.2.1 w m

/-- Every allowed atomic occupancy execution from an admitted amoebot instance
preserves physical validity. Initial validity comes from actual model admission. -/
theorem amoebaModel_admitted_run_physicallyValid (axes : MatterAxes) (goal : MatterGoal)
    (alg : (amoebaModel axes goal).Algo) (w : MatterInstance)
    (ha : (amoebaModel axes goal).admits alg w)
    (hs : axes.scheduler = .strong ∨ axes.scheduler = .sequential)
    (e : Execution (amoebaSystem (Fin w.n)) (alg.2.2.1.toAlgorithm w.n))
    (he : MatterGoal.runAdmissible axes alg.2.2.1 w e) :
    ∀ t, (∀ i, ((e.conf t i).1.1).WellFormed) ∧
      Exclusive (fun i => (e.conf t i).1.1) :=
  MatterGoal.runAdmissible_physicallyValid axes alg.2.2.1 w e hs ha.2.2 he

/-- The **model of the family `centralised-transformations`**: the modules of the
square grid, moved by a central controller.  The number of agents is the one
controller, and the measure of the family is the number of **moves**, that is,
the number of steps of the transformation.

Here the **team** is not a measure of the algorithm: the *modules* are the
particles of the model *programmable matter*, and they are moved by a single
central controller, which is the agent.  The plan is written for the instance it
transforms -- it is a sequence of shapes -- and it is uniform in the number of
modules, so **every** instance is admitted. -/
noncomputable def centralisedModel (axes : MatterAxes) (goal : MatterGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := Survey.CentralisedTransformations.Instance
  Algo := CentralPlan
  goal alg w := CentralGoal axes alg w
  Solves alg w := CentralGoal axes alg w
  team w := w.start.ncard
  size w := w.start.ncard
  edges _ := 0
  degree _ := 4
  agents _ := 1
  colours _ := 0
  bits _ _ := 0
  time alg w := centralTime axes alg w
  timeBounded alg w := ∃ m, CentralTimeBound axes alg w m
  -- every instance is admitted: the plan is uniform in the number of modules
  admits _ _ := True

/-- The **assembled model** of a variant of a family of programmable matter: the
assumptions of the variant, the instances of the family, the admissible
programs, the goal of the family and the measures it is scored by. -/
noncomputable def assemble (axes : MatterAxes) (goal : MatterGoal) : Model :=
  match goal.family with
  | .centralisedTransformations => centralisedModel axes goal
  | _ => amoebaModel axes goal

/-- The **assembled model carries the assumptions of the variant**. -/
theorem assemble_assumptions (axes : MatterAxes) (goal : MatterGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes goal := by
  rcases goal with ⟨f, m⟩
  cases f <;> rfl

/-! ## The example variants -/

/-- The axes of the variant `deterministic-chirality` of the family
`leader-election-amoebots` -- the **standard** variant of the family: constant
memory, a strong scheduler, a common chirality, particles that may move, and a
system that may disconnect temporarily ([Dufoulon2021Efficient]). -/
def deterministicChiralityAxes : MatterAxes where
  orientation := .chirality
  scheduler := .strong
  memory := .constant
  algorithm := .deterministic
  shape := .holes
  connectivity := .mayDisconnect
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The axes of the variant `universal` of the family `shape-formation-amoebots`:
randomised particles with constant memory and a common chirality, under the
sequential scheduler, from a hole-free configuration ([DiLuna2020Shape]). -/
def shapeFormationUniversalAxes : MatterAxes where
  orientation := .chirality
  scheduler := .sequential
  memory := .constant
  algorithm := .randomized
  shape := .simplyConnected
  connectivity := .connected
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The axes of the variant `sliding` of the family `centralised-transformations`:
the modules may rotate and slide ([Michail2019Transformation]).  The family
ignores the six axes of the model *programmable matter*. -/
def centralisedSlidingAxes : MatterAxes where
  orientation := .none
  scheduler := .weak
  memory := .oblivious
  algorithm := .deterministic
  shape := .holes
  connectivity := .connected
  mechanism := .sliding
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-- The axes of the variant `silbot` of the family `scattering-amoebots`:
oblivious, silent particles under the weak scheduler ([DAngelo2020Silent]); any start and no
connectivity condition, the family defaults of hub task 147. -/
def scatteringSilbotAxes : MatterAxes where
  orientation := .none
  scheduler := .weak
  memory := .oblivious
  algorithm := .deterministic
  shape := .any
  connectivity := .free
  mechanism := .rotation
  space := .threeD
  movement := .moving
  faultBudget := 0
  faultsConsistent := by decide

/-! ## The model is not vacuous -/

/-- The **trivial program** of a team of `n` particles: every particle believes
that it is the leader, and it never moves.  Its state is trivial, so it is
admissible for the `oblivious` value of the memory axis as well. -/
def trivialProgramOf (n : ℕ) : MatterProgram 1 1 where
  init := 0
  compute := fun _ _ _ => (.stay, (0, fun _ => none))
  leader := fun _ => True
  battery := fun _ => 0
  harvest := fun _ => 0
  spin := fun _ => ⟨0, by decide⟩
  particles := n
  bound := 0

/-- The **trivial program**: the trivial program of a team of **one** particle. -/
def trivialProgram : MatterProgram 1 1 := trivialProgramOf 1

/-- The trivial program of a team of `n` particles is admissible for the axes:
it is written for a team of particles, and it is state-blind. -/
theorem trivialProgramOf_admissible {n : ℕ} (hn : 0 < n) (axes : MatterAxes) :
    (trivialProgramOf n).Admissible axes := by
  cases mem : axes.memory with
  | oblivious =>
      simp only [MatterProgram.Admissible, mem]
      refine And.intro hn (And.intro (by omega) ?_)
      intro v s m
      rfl
  | constant =>
      simp only [MatterProgram.Admissible, mem]
      exact hn

/-- The trivial program is admissible for the axes of the standard variant of the
leader election. -/
theorem trivialProgram_admissible : trivialProgram.Admissible deterministicChiralityAxes :=
  trivialProgramOf_admissible (by decide) deterministicChiralityAxes

/-- The trivial program is admissible for the axes of the SILBOT variant of the
scattering, whose memory is `oblivious`. -/
theorem trivialProgram_admissible_silbot :
    trivialProgram.Admissible scatteringSilbotAxes :=
  trivialProgramOf_admissible (by decide) scatteringSilbotAxes

/-- A round in which the particles run the **trivial program** changes nothing:
the program never moves a particle and never changes a state. -/
theorem step_trivial {n : ℕ} (active : Set (Fin n)) (adv : Fin n → LocalOrientation)
    (c : Configuration (amoebaSystem (Fin n)) (Fin 1)) :
    step (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n) active adv c = c := by
  funext i
  by_cases hi : i ∈ active
  · -- the particle acts: it stays where it is, and it keeps its state
    have hpos : (step (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n) active adv c i).1.1
        = (c i).1.1 := by
      rw [step_active_position (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n)
        active adv c hi]
      rfl
    have hlight : (step (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n) active adv c i).1.2
        = (c i).1.2 := by
      rw [step_active_light (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n)
        active adv c hi]
    have hstate : (step (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n) active adv c i).2
        = (c i).2 := by
      rw [step_active (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n) active adv c hi]
      have hzero : ((trivialProgram.toAlgorithm n).compute (c i).2
          ((amoebaSystem (Fin n)).look adv (fun j => (c j).1) i)).1 = 0 := rfl
      rw [hzero]
      apply Fin.ext_iff.mpr
      exact (Nat.lt_one_iff.mp (c i).2.isLt).symm
    apply Prod.ext
    · apply Prod.ext
      · exact hpos
      · exact hlight
    · exact hstate
  · -- the particle does not act: nothing changes
    exact step_inactive (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n) active adv c hi

/-- The execution of the **trivial program**: the configuration never changes,
because the program never moves a particle and never changes a state. -/
noncomputable def trivialExecution {n : ℕ} (c : Configuration (amoebaSystem (Fin n)) (Fin 1))
    (sched : RoundSchedule (Fin n)) (adv : Fin n → LocalOrientation) :
    Execution (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n) where
  conf := execConf (trivialProgram.toAlgorithm n) sched (fun _ => adv) c
  sched := sched
  adv := fun _ => adv
  step_eq := by intro t; rfl

/-- The configurations of an execution of the **trivial program** never change. -/
theorem execConf_trivial {n : ℕ} (c : Configuration (amoebaSystem (Fin n)) (Fin 1))
    (sched : RoundSchedule (Fin n)) (adv : Fin n → LocalOrientation) (t : ℕ) :
    execConf (trivialProgram.toAlgorithm n) sched (fun _ => adv) c t = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step (amoebaSystem (Fin n)) (trivialProgram.toAlgorithm n) (sched t) adv
      (execConf (trivialProgram.toAlgorithm n) sched (fun _ => adv) c t) = c
    rw [step_trivial, ih]

/-- The configuration of the execution of the trivial program never changes. -/
theorem trivialExecution_conf {n : ℕ} (c : Configuration (amoebaSystem (Fin n)) (Fin 1))
    (sched : RoundSchedule (Fin n)) (adv : Fin n → LocalOrientation) (t : ℕ) :
    (trivialExecution c sched adv).conf t = c :=
  execConf_trivial c sched adv t

/-- In an **execution of the trivial program**, the configuration never changes. -/
theorem Execution.conf_trivial {n : ℕ} {e : Execution (amoebaSystem (Fin n))
    (trivialProgram.toAlgorithm n)} (t : ℕ) : e.conf (t + 1) = e.conf t := by
  rw [e.step_eq]
  exact step_trivial _ _ _

/-- In an **execution of the trivial program**, the state of every particle is the
state `0` in every round: the program never changes a state. -/
theorem Execution.state_trivial {n : ℕ} {e : Execution (amoebaSystem (Fin n))
    (trivialProgram.toAlgorithm n)} (t : ℕ) (i : Fin n) : (e.conf t i).2 = 0 := by
  have key : ∀ t, e.conf t = e.conf 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => exact (Execution.conf_trivial (e := e) t).trans ih
  rw [key]
  exact Subsingleton.elim _ _

/-- The **trivial instance** of the family `leader-election-amoebots`: a single
particle, contracted at the node `(0,0)`.  A configuration of one particle is
connected, so it is an instance of the family. -/
def leaderTrivialInstance : MatterInstance where
  n := 1
  init := fun _ => ⟨(0, 0), none⟩
  target := {(0, 0)}
  object := {(0, 0)}
  site₁ := (0, 0)
  site₂ := (0, 0)
  sources := ∅
  cost := 0
  colour := fun _ => false
  h := 0
  α := 1
  δ := 0

/-- The configuration of the trivial instance: the single node `(0,0)`. -/
theorem leaderTrivialInstance_occupied :
    leaderTrivialInstance.occupied = {(0, 0)} := by
  ext x
  simp [MatterInstance.occupied, leaderTrivialInstance, occupiedNodes, Amp.occupied]

/-- The configuration of the trivial instance is **connected**. -/
theorem leaderTrivialInstance_connected :
    ConnectedShape leaderTrivialInstance.occupied := by
  rw [leaderTrivialInstance_occupied]
  exact Survey.LeaderElectionAmoebots.connected_single (0, 0)

/-- The one-particle leader-election start is physically valid. -/
theorem leaderTrivialInstance_physicallyValid :
    leaderTrivialInstance.PhysicallyValid := by
  constructor
  · intro i
    fin_cases i
    simp [leaderTrivialInstance, Amp.WellFormed]
  · intro i j hij
    fin_cases i
    fin_cases j
    exact (hij rfl).elim

/-- The round schedule of the trivial execution: the single particle of the
instance acts in every round.  It is **sequential**, and so semi-synchronous. -/
def trivialSched : RoundSchedule (Fin 1) := fun _ => {⟨0, by decide⟩}

/-- The round schedule of the trivial execution is sequential. -/
theorem trivialSched_isSequential : IsSequential trivialSched := by
  refine ⟨?_, ?_⟩
  · intro t
    exact ⟨⟨0, by decide⟩, rfl⟩
  · intro p t
    refine ⟨t, le_rfl, ?_⟩
    simp only [trivialSched]
    exact Fin.ext_iff.mpr (Nat.lt_one_iff.mp p.isLt)

/-- The local orientations of the trivial execution: every particle labels the
local direction `0` as east and none of them is reflected, so they share a
common chirality. -/
def trivialAdv : Fin 1 → LocalOrientation := fun _ => ⟨0, false⟩

/-- The local orientations of the trivial execution share a common chirality. -/
theorem trivialAdv_chirality : CommonChirality trivialAdv := by
  intro p
  rfl

/-- The configuration of the trivial instance, as a configuration of the engine. -/
noncomputable def leaderTrivialConfig : Configuration (amoebaSystem (Fin 1)) (Fin 1) :=
  initialConfiguration (amoebaSystem (Fin 1)) (trivialProgram.toAlgorithm 1)
    (fun i => leaderTrivialInstance.init i)

/-- The nodes the particles of the trivial execution occupy: the single node
`(0,0)`. -/
theorem trivialExecution_occupied (t : ℕ) :
    occupiedNodes (fun i => ((trivialExecution leaderTrivialConfig trivialSched trivialAdv).conf t i).1.1)
      = {(0, 0)} := by
  have hconf : (trivialExecution leaderTrivialConfig trivialSched trivialAdv).conf t
      = leaderTrivialConfig :=
    trivialExecution_conf leaderTrivialConfig trivialSched trivialAdv t
  rw [hconf]
  ext x
  simp [leaderTrivialConfig, initialConfiguration, trivialProgram, leaderTrivialInstance,
    occupiedNodes, Amp.occupied]

/-- The configuration of the trivial execution is **connected** in every round: it
is the single node `(0,0)`. -/
theorem trivialExecution_connected (t : ℕ) :
    ConnectedShape (occupiedNodes
      (fun i => ((trivialExecution leaderTrivialConfig trivialSched trivialAdv).conf t i).1.1)) := by
  rw [trivialExecution_occupied t]
  exact Survey.LeaderElectionAmoebots.connected_single (0, 0)

/-- **The model of the standard variant of the leader election is not vacuous**:
the trivial instance -- a single particle -- is solved by the trivial program,
which elects that particle as the leader from the first round on. -/
theorem assemble_solves_the_trivial_instance :
    (assemble deterministicChiralityAxes leaderElectionGoal).Solves
      ⟨1, 1, ⟨trivialProgram, trivialProgram_admissible⟩⟩ leaderTrivialInstance := by
  change MatterGoal.solves deterministicChiralityAxes leaderElectionGoal
    trivialProgram leaderTrivialInstance
  refine ⟨?_, ?_⟩
  · refine ⟨trivialExecution leaderTrivialConfig trivialSched trivialAdv, rfl, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · exact trivialSched_isSequential
    · -- the fault budget of the variant is `0`: the run is fault-free
      exact deterministicChiralityAxes.faultsConsistent
    · intro t
      exact trivialAdv_chirality
  · intro e he
    refine ⟨?_, ?_, ?_⟩
    · change ConnectedAtEnds 0
        (fun t => occupiedNodes (fun i => (e.conf t i).1.1))
      have hpositions : (fun i => (e.conf 0 i).1.1) = leaderTrivialInstance.init := by
        funext i
        rw [he.1]
        rfl
      have hconn : ConnectedShape
          (occupiedNodes (fun i => (e.conf 0 i).1.1)) := by
        rw [hpositions]
        exact leaderTrivialInstance_connected
      exact ⟨hconn, hconn⟩
    · trivial
    · change Survey.LeaderElectionAmoebots.ExecutionGoal e trivialProgram.leader
      apply Survey.LeaderElectionAmoebots.executionGoal_of_flag e
        (⟨0, by decide⟩ : Fin leaderTrivialInstance.n) trivialProgram.leader
      intro t q
      have hstate : (e.conf t q).2 = (0 : Fin 1) :=
        Execution.state_trivial (e := e) t q
      rw [hstate]
      change True ↔ q = (⟨0, by decide⟩ : Fin 1)
      constructor
      · intro _
        apply Fin.ext
        exact Nat.lt_one_iff.mp q.isLt
      · intro _
        trivial

/-- The trivial leader-election witness is admitted: its team matches, its
single occupied node satisfies the initial shape axis, and the particle shape
is physically valid. -/
theorem assemble_admits_the_trivial_instance :
    (assemble deterministicChiralityAxes leaderElectionGoal).admits
      ⟨1, 1, ⟨trivialProgram, trivialProgram_admissible⟩⟩ leaderTrivialInstance := by
  exact ⟨rfl, leaderTrivialInstance_connected, leaderTrivialInstance_physicallyValid⟩

/-- Two particles on adjacent contracted nodes: a connected, exclusive start
for the two-leader task obstruction. -/
def leaderTwoInstance : MatterInstance := lineInstance 2

theorem leaderTwoInstance_connected : ConnectedShape leaderTwoInstance.occupied := by
  rw [leaderTwoInstance, lineInstance_occupied]
  exact lineNodes_connected 2 (by omega)

theorem leaderTwoInstance_physicallyValid : leaderTwoInstance.PhysicallyValid := by
  exact lineInstance_physicallyValid 2

/-- **The goal of the family is not met by every program**: on two adjacent
contracted nodes, the trivial program gives both particles the leader flag, so
there is no unique leader. This is a task counterexample on a physically valid
start; it does not make any paper-algorithm claim. -/
theorem assemble_goal_fails_for_two_leaders :
    ¬ (assemble deterministicChiralityAxes leaderElectionGoal).Solves
      ⟨1, 1, ⟨trivialProgramOf 2,
        trivialProgramOf_admissible (by decide) deterministicChiralityAxes⟩⟩
      leaderTwoInstance := by
  intro h
  obtain ⟨e, he⟩ := h.1
  obtain ⟨_, _, htask⟩ := h.2 e he
  have hagree : ∀ t p q, (Survey.LeaderElectionAmoebots.amoebaRun e trivialProgram.leader).leader t p
      = (Survey.LeaderElectionAmoebots.amoebaRun e trivialProgram.leader).leader t q := by
    intro t p q
    have hp : (e.conf t p).2 = 0 := Execution.state_trivial (e := e) t p
    have hq : (e.conf t q).2 = 0 := Execution.state_trivial (e := e) t q
    simp only [Survey.LeaderElectionAmoebots.amoebaRun]
    rw [hp, hq]
  exact Survey.LeaderElectionAmoebots.not_goal_of_agreeing (ι := Fin 2) (by decide) hagree htask

theorem assemble_admits_two_leader_instance :
    (assemble deterministicChiralityAxes leaderElectionGoal).admits
      ⟨1, 1, ⟨trivialProgramOf 2,
        trivialProgramOf_admissible (by decide) deterministicChiralityAxes⟩⟩
      leaderTwoInstance := by
  exact ⟨rfl, leaderTwoInstance_connected, leaderTwoInstance_physicallyValid⟩

/-- A one-particle program has measured election time zero: its sole particle
is already the leader in every admitted execution. -/
theorem amoeba_time_measured :
    (amoebaModel deterministicChiralityAxes leaderElectionGoal).time
      ⟨1, 1, ⟨trivialProgram, trivialProgram_admissible⟩⟩ leaderTrivialInstance = 0 ∧
    (amoebaModel deterministicChiralityAxes leaderElectionGoal).timeBounded
      ⟨1, 1, ⟨trivialProgram, trivialProgram_admissible⟩⟩ leaderTrivialInstance := by
  have hb : MatterTimeBound deterministicChiralityAxes leaderElectionGoal
      trivialProgram leaderTrivialInstance 0 := by
    refine ⟨assemble_solves_the_trivial_instance.1, ?_⟩
    intro e he
    have hg : MatterTaskAt .leaderElection trivialProgram leaderTrivialInstance e 0 := by
      refine ⟨⟨0, by decide⟩, ?_⟩
      intro t ht i
      have hs : (e.conf t i).2 = (0 : Fin 1) := Execution.state_trivial (e := e) t i
      rw [hs]
      change True ↔ i = (⟨0, by decide⟩ : Fin 1)
      constructor
      · intro _; apply Fin.ext; exact Nat.lt_one_iff.mp i.isLt
      · intro _; trivial
    exact ⟨⟨0, 0, le_rfl, hg⟩, fun T _ => ⟨0, Nat.zero_le T, hg⟩⟩
  exact ⟨Nat.eq_zero_of_le_zero (matterTime_le hb), ⟨0, hb⟩⟩

/-- A declared bound cannot make two leaders into a bounded-time election. -/
theorem amoeba_time_not_free :
    ¬ (amoebaModel deterministicChiralityAxes leaderElectionGoal).timeBounded
      ⟨1, 1, ⟨trivialProgramOf 2,
        trivialProgramOf_admissible (by decide) deterministicChiralityAxes⟩⟩
      leaderTwoInstance := by
  rintro ⟨m, hex, hall⟩
  obtain ⟨e, he⟩ := hex
  obtain ⟨T, t, ht, a, ha⟩ := (hall e he).1
  have h0 := ha t le_rfl (0 : Fin 2)
  have h1 := ha t le_rfl (1 : Fin 2)
  have hs0 : (e.conf t (0 : Fin 2)).2 = 0 := Execution.state_trivial (e := e) t (0 : Fin 2)
  have hs1 : (e.conf t (1 : Fin 2)).2 = 0 := Execution.state_trivial (e := e) t (1 : Fin 2)
  rw [hs0] at h0
  rw [hs1] at h1
  have eq0 : (0 : Fin 2) = a := h0.mp trivial
  have eq1 : (1 : Fin 2) = a := h1.mp trivial
  have : (0 : Fin 2) = 1 := eq0.trans eq1.symm
  exact (by decide : (0 : Fin 2) ≠ 1) this

/-! ## The three shapes the assembler fixes -/

/-- **The team is a measure of the algorithm**: the number of agents an
algorithm uses is the measure `agents` of the algorithm, and the framework's
`team` -- which is a function of the instance -- is the team of the instance.
The two are tied together by `admits`: the model admits an algorithm on the
instances of its own team. -/
theorem amoebaModel_team_is_the_measure_of_the_algorithm (axes : MatterAxes)
    (goal : MatterGoal) :
    ∀ alg : (amoebaModel axes goal).Algo,
      (amoebaModel axes goal).agents alg = alg.2.2.1.particles := by
  intro alg
  rfl

/-- **The instances the algorithm admits** have its team, satisfy the initial
shape axis, and are physically valid. This ties the algorithm's team measure to
the instances it is written for without treating overlapping or malformed
particle shapes as legal starts.

What this rules out: a model in which the algorithm is admitted on the instances
of *every* team, and one in which it is admitted on none: the first would let a
claim pass for the wrong team, and the second would refute every claim of the
survey for the shape of the model alone. -/
theorem amoebaModel_admits_the_instances_of_its_own_team (axes : MatterAxes)
    (goal : MatterGoal) (alg : (amoebaModel axes goal).Algo)
    (w : (amoebaModel axes goal).World) :
    (amoebaModel axes goal).admits alg w ↔
      w.n = alg.2.2.1.particles ∧ Shape.holds axes.shape w.occupied ∧
        w.PhysicallyValid := by
  rfl

/-- **There is an instance at every size the family admits**: for every number
of particles, there is an instance of the amoebot families with that many
particles, and its configuration is a **connected** one -- it satisfies the
level-0 value of the **shape** axis.

What this rules out: a model in which the algorithm has *no* instance.  Such a
model refutes every claim of the survey for the shape of the model alone, and
not because of anything the survey says. -/
theorem amoebaModel_has_an_instance_at_every_admissible_size (axes : MatterAxes)
    (goal : MatterGoal) (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : (amoebaModel axes goal).World,
      w.n = k ∧ Shape.holds .holes w.occupied ∧ w.PhysicallyValid := by
  refine ⟨lineInstance k, rfl, ?_, lineInstance_physicallyValid k⟩
  rw [lineInstance_occupied]
  exact lineNodes_connected k hk

/-- If a team has an instance satisfying the shape axis and physical initial
validity, the model has a program of that team admitted on that instance. -/
theorem amoebaModel_admits_an_algorithm_of_every_team (axes : MatterAxes)
    (goal : MatterGoal) (k : ℕ) (hk : 1 ≤ k)
    (hvalid : ∃ w : MatterInstance, w.n = k ∧
      Shape.holds axes.shape w.occupied ∧ w.PhysicallyValid) :
    ∃ alg : (amoebaModel axes goal).Algo, (amoebaModel axes goal).agents alg = k ∧
      ∃ w : (amoebaModel axes goal).World, (amoebaModel axes goal).admits alg w := by
  obtain ⟨w, hw, hshape, hphysical⟩ := hvalid
  refine ⟨⟨1, 1, ⟨trivialProgramOf k, trivialProgramOf_admissible hk axes⟩⟩, rfl, ?_⟩
  exact ⟨w, hw, hshape, hphysical⟩

/-- **A fault-free variant has no fault budget**: the budget of a variant is a
field of its axes, and the axes say that the amoebot model is fault-free, so
the budget of the variant is `0`.  This is what rules out the second flaw --
the budget being a property of the instance: the budget of the variant is `0`
whatever the instance is. -/
theorem MatterAxes.faultFree_has_no_budget (axes : MatterAxes) : axes.faultBudget = 0 :=
  axes.faultsConsistent

/-- **The fault budget is read from the axes**: the environment of an execution
reads the budget of the variant, and the instance carries no fault at all. -/
theorem MatterEnv_reads_the_budget_from_the_axes {n : ℕ} {S : Type*}
    {alg : Algorithm (amoebaSystem (Fin n)) S} (axes : MatterAxes) (T : ℕ)
    (e : Execution (amoebaSystem (Fin n)) alg) (henv : MatterEnv axes T e) :
    MatterFaults.holdsRun axes.faultBudget e :=
  henv.2.1

/-- **The centralised model admits every instance**: the plan of the family
`centralised-transformations` is written for the instance it transforms, and it
is uniform in the number of modules, so every instance is admitted. -/
theorem centralisedModel_admits_every_instance (axes : MatterAxes) (goal : MatterGoal)
    (alg : (centralisedModel axes goal).Algo) (w : (centralisedModel axes goal).World) :
    (centralisedModel axes goal).admits alg w := by
  trivial

/-! ## The inclusions between the values of the axes -/

/-- **The sequential scheduler is the strong one**: the activations of the
sequential scheduler are atomic and fair ([DiLuna2020Shape], §2). -/
theorem Scheduler.sequential_is_strong {ι : Type*} {σ : RoundSchedule ι}
    (h : Scheduler.schedule .sequential σ) : Scheduler.schedule .strong σ :=
  h

/-- **The strong scheduler is the weak one**: the weak scheduler places no
constraint at all on the activations.

This is the inclusion between the two values on the **round schedule**.  The
inclusion on the **run** -- the one the environment reads -- is
`Scheduler.strong_is_async`: a run under the strong scheduler is the trace of a
fair asynchronous execution, and so it satisfies the weak value. -/
theorem Scheduler.strong_is_weak {ι : Type*} {σ : RoundSchedule ι}
    (_h : Scheduler.schedule .strong σ) : Scheduler.schedule .weak σ :=
  trivial

/-- **A common direction together with a common chirality is a full common
orientation**: the compass of the model ([Chalopin2026Stationary]). -/
theorem Orientation.direction_and_chirality {ι : Type*} {adv : ι → LocalOrientation}
    (hd : Orientation.holds .direction adv) (hc : Orientation.holds .chirality adv) :
    Orientation.holds .full adv :=
  CommonDirection.full_of_chirality hd hc

/-- **A full common orientation gives a common direction**. -/
theorem Orientation.full_is_direction {ι : Type*} {adv : ι → LocalOrientation}
    (h : Orientation.holds .full adv) : Orientation.holds .direction adv :=
  FullOrientation.commonDirection h

/-- **A hole-free shape is a connected one**: the simply connected shape is
connected, and it encloses no empty node ([Briones2023Asynchronous]). -/
theorem Shape.simplyConnected_is_holes {S : Set Node}
    (h : Shape.holds .simplyConnected S) : Shape.holds .holes S :=
  h.1

/-- **A system that stays connected is connected at the two ends**. -/
theorem Connectivity.connected_is_mayDisconnect {S : ℕ → Set Node} (T : ℕ)
    (h : Connectivity.holds .connected T S) : Connectivity.holds .mayDisconnect T S :=
  h.connectedAtEnds T

/-- **An oblivious rule is a constant-memory one**: a particle that reads no flag
of its neighbours and carries no memory can be run in the constant-memory model
([DAngelo2020Silent]). -/
def Memory.oblivious_is_constant {View Act : Type*}
    (f : ObliviousRule View Act) : ConstantMemoryRule View Act (Fin 1) :=
  Survey.EnergyDistributionAmoebots.obliviousAsConstant f

/-- **A deterministic rule is a randomised one**: the randomised rule that ignores
the coin is the deterministic rule. -/
def Randomness.deterministic_is_randomized {I O : Type*}
    (f : DeterministicRule I O) : RandomizedRule I O :=
  Survey.EnergyDistributionAmoebots.deterministicAsRandomized f

/-- **A rotation is a rotation and a sliding**: the mechanism of the variant
`sliding` contains the one of the variant `rotation`
([Michail2019Transformation], §2). -/
theorem Mechanism.rotation_is_sliding {S : Set (ℤ × ℤ)} {p p' : ℤ × ℤ}
    (h : Mechanism.move .rotation S p p') : Mechanism.move .sliding S p p' :=
  Problems.RotationMove.rotationOrSliding h

/-- **The planar structures are a special case of the three-dimensional ones**:
the triangular lattice is embedded in the face-centred cubic lattice
([Gmyr2020Tile], §2). -/
theorem Space.twoD_is_threeD (x : ℤ × ℤ) : FCCNode (triToFCC x) :=
  Problems.triToFCC_node x

end MobilityMatters.Assemble.Matter
