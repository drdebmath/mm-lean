module

public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# The Look–Compute–Move engine

Every model of the survey is a sequence of **rounds**.  In each round the entities
that the scheduler activates perform one atomic **Look–Compute–Move** cycle
([Suzuki1999Formation], §2; [Das2016Lights], §1): *Look* takes a snapshot of the
world, *Compute* decides what to do, and *Move* changes the entity's position.
The round schedule is the sequence `A = A_0, A_1, …` of the sets of active entities
of [Suzuki1999Formation], §2, and a robot that is not active does not move.
This file gives that engine once, with no geometry and no graph, so that the domain
layers (`Graphs`, `Plane`, `Matter`) only have to say what their entities are.

* `System` says what the world consists of: the **position** of an entity, the
  **light** (the part of an entity's memory that the others can see, i.e. its
  *colour*), the **view** returned by *Look*, the action produced by *Compute*, and
  the adversary's per-round choices (frames, non-rigid stops, ...).
* `Algorithm` is the program the entities run -- the same program for every entity,
  as the survey's *anonymous* setting requires -- together with their internal
  state.
* `step` is one round: the active entities run their cycle, the inactive ones are
  left exactly as they were.
* `Execution` is an infinite sequence of configurations, the round schedule, and the
  adversary's choices that produce it.
* `RelaxedExecution` is the **run** of the faulty models: the same data, with the
  requirement that the configurations be produced by `step` imposed only at the
  correct entities.  It is called `Run` in the models, and `Run.pos`, `Run.light`
  and `Run.state` read a run.
* `ExecUnder` restricts the schedule of an execution by a scheduler predicate
  (`IsFSync`, `IsSSync`, `IsSequential`, ...): this is how the survey's *scheduler*
  axis enters the engine.

The engine is deliberately *round based*: the asynchronous schedulers of
[MobilityMatters.Schedule] are described there, and the relation between an
asynchronous execution and the rounds it induces is left to the domain layers.
-/

namespace MobilityMatters.Common

open MobilityMatters.Schedule

variable {ι : Type*}

/-! ## The system -/

/-- A **Look–Compute–Move system** over a type `ι` of entities: what the world
consists of, what an entity perceives in *Look*, and what it may do in *Move*.

* `Pos` is where an entity is: a point of the plane, a node of a graph, the head and
  the tail of an amoebot.
* `Light` is the part of an entity's memory that the others can see: its *colour*.
  Use `Unit` in a model without lights (the survey's *oblivious* robots).  In the
  *luminous* model the colour is changed by the robot itself at the end of its
  *Compute* ([Das2016Lights], §1), which is what `Algorithm.compute` returns.
* `Snap` is what *Look* returns: the **view** of the configuration that the entity
  perceives.
* `Act` is what *Compute* outputs: a destination, a port, an expansion, a request
  to stay or to stop.
* `Adv` is the adversary's per-round choice: the frames of the robots, a non-rigid
  stop, the orientation of the view, ...
* `look` is the *Look* phase: the adversary's choice and the configuration of
  positions and lights are given, and the view of entity `i` is returned.
* `move` is the *Move* phase: the adversary's choice, the configuration of positions
  and lights, the entity and the action chosen by *Compute* are given, and the new
  position of the entity is returned.

The round is atomic: all the entities look at the same configuration and move
simultaneously, and the *Move* of an entity is computed from the configuration at the
beginning of the round, so that an entity cannot react to the move of another
entity within the round. -/
structure System (ι : Type*) where
  /-- Where an entity is. -/
  Pos : Type*
  /-- The part of an entity's memory that others can see: its colour. -/
  Light : Type*
  /-- What an entity perceives in *Look*: its view of the configuration. -/
  Snap : Type*
  /-- What *Compute* outputs: a destination, a port, an expansion, a request to stay
  or to stop. -/
  Act : Type*
  /-- The adversary's per-round choice. -/
  Adv : Type*
  /-- *Look*: the view of entity `i`, given the adversary's choice and the
  configuration of positions and lights. -/
  look : Adv → (ι → Pos × Light) → ι → Snap
  /-- *Move*: the new position of entity `i`, given the adversary's choice, the
  configuration of positions and lights, the entity, and the action chosen by
  *Compute*. -/
  move : Adv → (ι → Pos × Light) → ι → Act → Pos

/-! ## The algorithm -/

/-- An **algorithm**: the program that every entity of a system runs.  The survey's
*anonymous* setting requires one program for all the robots, so the algorithm does
not depend on the identity of the entity.

* `init` is the internal state of an entity at the beginning of the execution.
* `initLight` is the colour an entity shows before its first *Compute*.
* `compute` is the *Compute* phase: it maps the internal state and the view to the
  new internal state, the new colour and the action to be performed.  The colour is
  part of the output, so a model in which the colours may change is a model of this
  interface. -/
structure Algorithm (sys : System ι) (S : Type*) where
  /-- The internal state of an entity before the first round. -/
  init : S
  /-- The colour an entity shows before the first round. -/
  initLight : sys.Light
  /-- *Compute*: the new internal state, the new colour and the action. -/
  compute : S → sys.Snap → S × sys.Light × sys.Act

/-! ## Configurations and rounds -/

/-- A **configuration**: for every entity, its position and its light, together with
its internal state. -/
def Configuration (sys : System ι) (S : Type*) := ι → (sys.Pos × sys.Light) × S

/-- The initial configuration of a system: the entities stand at the given positions,
with the initial colour and the initial internal state of the algorithm. -/
def initialConfiguration (sys : System ι) (alg : Algorithm sys S) (pos : ι → sys.Pos) :
    Configuration sys S :=
  fun i => ((pos i, alg.initLight), alg.init)

/-- One **round** of the Look–Compute–Move engine: every entity in `active` performs
one atomic cycle (*Look*, *Compute*, *Move*), and every entity that is not active is
left exactly as it was.

The definition is `noncomputable`, because the membership of an entity in the set
of active entities is decided classically; the entities' behaviour is nevertheless
a function of the data given to it. -/
noncomputable def step {S : Type*} (sys : System ι) (alg : Algorithm sys S)
    (active : Set ι) (adv : sys.Adv) (c : Configuration sys S) : Configuration sys S :=
  open Classical in
  fun i =>
    if i ∈ active then
      let out := alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i)
      ((sys.move adv (fun j => (c j).1) i out.2.2, out.2.1), out.1)
    else
      c i

/-- An entity that is not activated in a round does not move at all: its position,
its colour and its internal state are unchanged.  This is the rule of
[Suzuki1999Formation], §2: a robot that is not in the set `A_t` of active robots
keeps its position. -/
theorem step_inactive {S : Type*} (sys : System ι) (alg : Algorithm sys S) (active : Set ι)
    (adv : sys.Adv) (c : Configuration sys S) {i : ι} (hi : i ∉ active) :
    step sys alg active adv c i = c i := by
  simp only [step, ite_eq_right hi]

/-- An entity that is activated in a round ends the round with the internal state
that its *Compute* returns. -/
theorem step_active {S : Type*} (sys : System ι) (alg : Algorithm sys S) (active : Set ι)
    (adv : sys.Adv) (c : Configuration sys S) {i : ι} (hi : i ∈ active) :
    (step sys alg active adv c i).2 =
      (alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i)).1 := by
  simp only [step, ite_eq_left hi]

/-- An entity that is activated in a round moves to the position that its *Move*
returns, computed from the configuration at the beginning of the round: this is the
atomicity of the round. -/
theorem step_active_position {S : Type*} (sys : System ι) (alg : Algorithm sys S)
    (active : Set ι) (adv : sys.Adv) (c : Configuration sys S) {i : ι} (hi : i ∈ active) :
    (step sys alg active adv c i).1.1 =
      sys.move adv (fun j => (c j).1) i
        (alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i)).2.2 := by
  simp only [step, ite_eq_left hi]

/-- An entity that is activated in a round shows the colour that its *Compute*
returns at the end of the round. -/
theorem step_active_light {S : Type*} (sys : System ι) (alg : Algorithm sys S)
    (active : Set ι) (adv : sys.Adv) (c : Configuration sys S) {i : ι} (hi : i ∈ active) :
    (step sys alg active adv c i).1.2 =
      (alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i)).2.1 := by
  simp only [step, ite_eq_left hi]

/-- In a round in which no entity is activated, nothing happens at all. -/
theorem step_of_no_active {S : Type*} (sys : System ι) (alg : Algorithm sys S)
    (adv : sys.Adv) (c : Configuration sys S) :
    step sys alg ∅ adv c = c := by
  funext i
  simp only [step, ite_eq_right (fun h => (Set.mem_empty_iff_false i).mp h)]

/-! ## Executions -/

/-- An **execution**: an infinite sequence of configurations, the round schedule
that says which entities are activated in each round, and the adversary's per-round
choices, such that the configurations are exactly those produced by `step`.

The configuration `conf 0` is the initial configuration of the execution. -/
structure Execution (sys : System ι) {S : Type*} (alg : Algorithm sys S) where
  /-- The configuration at the beginning of round `t`. -/
  conf : ℕ → Configuration sys S
  /-- The round schedule: the entities activated in each round. -/
  sched : RoundSchedule ι
  /-- The adversary's choice in each round. -/
  adv : ℕ → sys.Adv
  /-- The configurations are produced by `step`. -/
  step_eq : ∀ t, conf (t + 1) = step sys alg (sched t) (adv t) (conf t)

/-- An execution is determined by its initial configuration, its schedule and the
adversary's choices: the engine is deterministic. -/
theorem Execution.unique {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {e e' : Execution sys alg} (h0 : e.conf 0 = e'.conf 0) (hs : e.sched = e'.sched)
    (ha : e.adv = e'.adv) : e.conf = e'.conf := by
  have key : ∀ t, e.conf t = e'.conf t := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [e.step_eq t, e'.step_eq t, ih, hs, ha]
  funext t
  exact key t

/-- An entity that is not activated in round `t` of an execution is exactly where it
was at the beginning of that round. -/
theorem Execution.inactive_unchanged {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    {e : Execution sys alg} {t : ℕ} {i : ι} (hi : i ∉ e.sched t) :
    e.conf (t + 1) i = e.conf t i := by
  rw [e.step_eq t]
  exact step_inactive sys alg (e.sched t) (e.adv t) (e.conf t) hi

/-! ## The relaxed execution -/

/-- A **relaxed execution**: the data of an `Execution` -- the sequence of
configurations, the round schedule and the adversary's per-round choices -- with the
requirement that the configurations be produced by `step` *relaxed*: the requirement is
imposed only at the correct entities, while the faulty ones are free to do anything.

This is the *faulty execution* of the fault models of `Common/Faults.lean`. -/
structure RelaxedExecution (sys : System ι) {S : Type*} (alg : Algorithm sys S) where
  /-- The configuration at the beginning of round `t`. -/
  conf : ℕ → Configuration sys S
  /-- The round schedule: the entities activated in each round. -/
  sched : RoundSchedule ι
  /-- The adversary's choice in each round. -/
  adv : ℕ → sys.Adv

/-- The entity `i` **follows the algorithm** in round `t` of the relaxed execution
`e`: it ends the round exactly where the engine `step` puts it. -/
def RelaxedExecution.FollowsStep {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) (t : ℕ) (i : ι) : Prop :=
  e.conf (t + 1) i = step sys alg (e.sched t) (e.adv t) (e.conf t) i

/-- An entity that follows the algorithm and that the schedule does not activate does
not change at all: the relaxed execution agrees with the engine of `Common/Round.lean`
there.  A *faulty* entity may of course change even so. -/
theorem RelaxedExecution.inactive_unchanged {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} {e : RelaxedExecution sys alg} {t : ℕ} {i : ι}
    (hstep : e.FollowsStep t i) (hi : i ∉ e.sched t) : e.conf (t + 1) i = e.conf t i := by
  have h := step_inactive sys alg (e.sched t) (e.adv t) (e.conf t) hi
  rw [← h]
  exact hstep

/-- The relaxed execution of an ordinary execution: the same configurations, the same
schedule and the same adversary's choices. -/
def Execution.toRelaxed {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) : RelaxedExecution sys alg :=
  { conf := e.conf, sched := e.sched, adv := e.adv }

/-- A relaxed execution in which every entity follows the algorithm in every round
*is* an ordinary execution. -/
def RelaxedExecution.toExecution {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : RelaxedExecution sys alg) (h : ∀ t i, e.FollowsStep t i) : Execution sys alg where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  step_eq := by
    intro t
    funext i
    exact h t i

/-! ## The run and its readers -/

/-- The **run** of an algorithm: a relaxed execution.  This is the type the models
quantify over -- a run may be faulty, and the fault models of `Common/Faults.lean`
say in which way. -/
abbrev Run (sys : System ι) {S : Type*} (alg : Algorithm sys S) :=
  RelaxedExecution sys alg

/-- The **position** of the entity `i` in the round `t` of the run. -/
def Run.pos {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Run sys alg) (t : ℕ) (i : ι) : sys.Pos :=
  (e.conf t i).1.1

/-- The **light** -- the colour -- of the entity `i` in the round `t` of the run. -/
def Run.light {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Run sys alg) (t : ℕ) (i : ι) : sys.Light :=
  (e.conf t i).1.2

/-- The **state** -- the internal memory -- of the entity `i` in the round `t` of
the run. -/
def Run.state {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Run sys alg) (t : ℕ) (i : ι) : S :=
  (e.conf t i).2

/-- The run of an ordinary execution: the same configurations, the same schedule
and the same adversary's choices. -/
def Execution.toRun {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) : Run sys alg :=
  e.toRelaxed

/-! ## Schedulers -/

/-- An execution **under** a scheduler predicate: its round schedule satisfies `P`.
The predicate is one of the values of the survey's *scheduler* axis, for instance
`IsFSync` (every entity acts in every round) or `IsSSync` (a non-empty subset of the
entities, chosen by a fair adversary, acts in every round; the *Atom* model of
[Prencipe2007Impossibility]). -/
def ExecUnder {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (P : RoundSchedule ι → Prop) (e : Execution sys alg) : Prop :=
  P e.sched

/-- A **fully synchronous execution** is an execution in which every entity is
activated in every round: the *synchronous* case of [Suzuki1999Formation], §2. -/
def FSExec {sys : System ι} {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) : Prop :=
  ExecUnder IsFSync e

/-- A **semi-synchronous execution** is an execution in which, in every round, a
non-empty subset of the entities chosen by a fair adversary is activated. -/
def SSExec {sys : System ι} {S : Type*} {alg : Algorithm sys S} (e : Execution sys alg) : Prop :=
  ExecUnder IsSSync e

/-- **FSYNC is SSYNC**: a fully synchronous execution is also a semi-synchronous
one, since activating all the entities in every round is a fair way of activating a
non-empty subset of them in every round.  This is the inclusion between the two
values of the survey's *scheduler* axis, and it is what lets an algorithm proved
under FSYNC be used under SSYNC. -/
theorem ExecUnder.fsync_isSSync {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    [Nonempty ι] {e : Execution sys alg} (h : ExecUnder IsFSync e) : ExecUnder IsSSync e := by
  have h' : IsFSync e.sched := h
  exact h'.isSSync

/-- In particular, a fully synchronous execution is semi-synchronous. -/
theorem FSExec.isSSExec {sys : System ι} {S : Type*} {alg : Algorithm sys S} [Nonempty ι]
    {e : Execution sys alg} (h : FSExec e) : SSExec e :=
  h.fsync_isSSync

/-! ## A tiny example

A toy system with two robots on the non-negative integers (a line), without lights.
Each robot sees the position of both robots, and its action is a displacement to the
right.  The algorithm counts how many rounds it has been active and takes one step
to the right each time.  Under FSYNC there is an execution: both robots walk to the
right, one node per round. -/

/-- The toy system: two robots on the line `ℕ`, without lights.  The type of a
position, of a colour and of an action is written out at each use, because the
fields of a `System` are universe-polymorphic and their projections do not reduce
during instance search. -/
def lineSystem : System (Fin 2) where
  Pos := ℕ
  Light := Unit
  Snap := Fin 2 → ℕ
  Act := ℕ
  Adv := Unit
  look := fun _ c _ => fun j => (c j).1
  move := fun _ c i a => ((c i).1 : ℕ) + a

/-- The toy algorithm: a robot remembers how many rounds it has been active, and
moves one step to the right every round. -/
def lineAlg : Algorithm lineSystem ℕ where
  init := 0
  initLight := ()
  compute := fun s _ => (s + 1, (), (1 : ℕ))

/-- The configuration of the toy execution at round `t`: both robots stand at `t` and
have been active for `t` rounds. -/
def lineConf (t : ℕ) : Configuration lineSystem ℕ := fun _ => (((t : ℕ), ()), t)

/-- A fully synchronous execution of the toy system: in every round both robots take
one step to the right. -/
def lineExec : Execution lineSystem lineAlg where
  conf := lineConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [step, lineSystem, lineAlg, lineConf, Set.mem_univ]

/-- The toy execution is fully synchronous: every robot acts in every round. -/
theorem lineExec_isFSync : ExecUnder IsFSync lineExec := by
  simp [ExecUnder, lineExec, IsFSync]

/-- The toy execution is therefore semi-synchronous as well. -/
theorem lineExec_isSSync : ExecUnder IsSSync lineExec := by
  have : Nonempty (Fin 2) := ⟨⟨0, by decide⟩⟩
  exact (lineExec_isFSync).fsync_isSSync

/-- After `t` rounds of the toy execution, both robots have walked `t` nodes to the
right. -/
theorem lineExec_position (t : ℕ) (i : Fin 2) : (lineExec.conf t i).1.1 = t := rfl

end MobilityMatters.Common
