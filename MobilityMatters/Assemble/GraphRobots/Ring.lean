module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Multiplicity
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Common.Faults
public import MobilityMatters.Common.Frames
public import MobilityMatters.Common.Async
public import MobilityMatters.Graphs.Agents
public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Graphs.Robots
public import MobilityMatters.Graphs.TriangularGrid
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Plane.Lights
public import MobilityMatters.Problems.Exploration
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Survey.ExplorationLuminous.Goal
public import MobilityMatters.Survey.ObliviousExploration.Goal
public import MobilityMatters.Survey.RingDeployment.Goal
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Assemble.GraphRobots.Axes
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring.Base
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.System
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults

@[expose] public section

/-!
# The luminous robots on graphs: The robots on a ring: the graph model (`graphModel`) and the papers' view (`obliviousRingModel`)

Split from `Assemble/GraphRobots.lean` on 12 Nov 2026, verbatim and in the same namespace (the
full names are unchanged); `Assemble/GraphRobots.lean` is the assembler and imports every part.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The model of the robots on a ring -/

/-- An algorithm is **admissible** for the axes when it respects the memory
axis: the oblivious robots have no light at all and no memory
([Flocchini2016Constant], §2; [Suzuki1999Formation], §2) -- a light with a
single colour and a single state, which is what the survey means by "a robot
with `c = 1` colour" -- and the luminous robots carry a light with the number of
colours they declare ([Das2016Lights], §1).  In every case the program has **one
state**: the light is the luminous robot's only persistent memory (LUMI, FSTA,
FCOM), so a program may not keep internal states beside it (defect queue item 28,
12 Nov 2026). -/
def GraphRobotAlgorithm.Admissible (axes : GraphRobotAxes) (alg : GraphRobotAlgorithm) : Prop :=
  (axes.memory = .none → alg.colours = 1 ∧ alg.states = 1) ∧
    (axes.memory = .both → 1 ≤ alg.colours) ∧
    -- the light is the robot's only memory (defect queue item 28, 12 Nov 2026)
    alg.states = 1

/-- The **start configuration** of a program on an instance, under a start policy
(S5): the program's placement when the start is designated, the instance's (the
adversary's) otherwise. -/
def GraphRobotProgram.startConfig (p : GraphRobotProgram c K) (s : StartPolicy)
    (w : GraphRobotInstance) (φ : ℕ) :
    Configuration (graphSystem w.n w.hn φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (graphSystem w.n w.hn φ (Fin c) p.robots) (p.toAlgorithm w.n w.hn φ)
    (s.pick (p.initPos w.n w.hn) (w.start p.robots))

/-- **A designated start is the program's**. -/
theorem GraphRobotProgram.startConfig_designated (p : GraphRobotProgram c K)
    (w : GraphRobotInstance) (φ : ℕ) :
    p.startConfig .designated w φ = p.initialConfig w.n w.hn φ := rfl

/-- The **environment** of an execution: the frames the chirality axis allows,
the exclusivity of the configurations, and the faults the axes allow.

* the frames: with a common chirality the adversary may not flip the ring
  ([Blin2010Exclusive]; [Bramas2023Chirality]); the frames may be re-chosen in
  every round, which is the *self-inconsistent* model of [Darwich2023Torus], §2;
* the exclusivity: with exclusive robots no two robots stand on the same node
  ([Blin2010Exclusive]);
* the faults: at most `f` robots crash, and they stay visible
  ([Ooshita2024Crash]).  The run is a **relaxed** execution (S1): only the robots
  that are not faulty follow the algorithm, so a crashed robot really stops.  The budget `f` is the one of the **variant**
  (`axes.crashes`), and not one of the instance: the instance says nothing
  about the faults, and a fault-free variant has budget `0`. -/
def graphEnv (axes : GraphRobotAxes)
    {c K : ℕ} {p : GraphRobotProgram c K} {n : ℕ} {hn : 2 ≤ n} {φ : ℕ}
    (e : GraphRobotProgram.Run p n hn φ) : Prop :=
  (∀ t i, axes.chirality = .common → e.adv t i ∈ Graphs.RingChirality.Allowed n hn .common) ∧
    (axes.exclusivity = .exclusive →
      ∀ (t : ℕ) (i j : Fin p.robots), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1) ∧
    (axes.faults = .none → NoFaults e) ∧
    (axes.faults = .crash → CrashFaults axes.crashes e) ∧
    (axes.faults = .weakByzantine → Byzantine axes.crashes e) ∧
    (axes.faults = .strongByzantine → Byzantine axes.crashes e)

-- `emptyCrashData` and `Execution.faultsOk` are in `Assumptions/Model/Faults.lean` (moved verbatim
-- on 13 Nov 2026).

/-- The **goal** of the two exploration families, read on an execution.

* the family `exploration-luminous`: the goals of
  `Survey/ExplorationLuminous/Goal.lean` (`PerpetualGoal`), with **termination read on
  the configuration** as in `oblivious-exploration` (every node visited, and from some
  round on no robot moves or changes its light: the luminous papers' terminal
  configuration).  Since defect queue item 28 the light is the only memory, so a
  "stopped" internal state cannot be read (item 32, 12 Nov 2026).  The perpetual goal is read with `PerpetualGoalWithCrashes`: a
  crashed robot stays visible -- it is a landmark for the others -- but it does
  not count towards the goal, since a robot that lies still on a node would
  otherwise "visit" it for ever ([Ooshita2024Crash], §3).  When no robot may
  crash, the reading is the plain perpetual goal
  (`perpetualGoalWithCrashes_of_alive`);
* the family `oblivious-exploration`: the goals of
  `Survey/ObliviousExploration/Goal.lean` (`TerminatingGoal`,
  `ExclusivePerpetualGoal`, `BothGoal`).

The crash budget the perpetual goal is read against is the one of the
**variant** (`axes.crashes`), and not one of the instance. -/
def graphGoal (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    {c K : ℕ} {p : GraphRobotProgram c K} {n : ℕ} {hn : 2 ≤ n} {φ : ℕ}
    (e : GraphRobotProgram.Run p n hn φ) : Prop :=
  match family with
  | .explorationLuminous =>
    match kind with
    | .terminating =>
      -- item 32: the light is the only memory, so termination is read on the configuration
      Survey.ObliviousExploration.TerminatingGoal e.conf
    | .perpetual =>
      ∀ d : CrashData e, AtMostFaulty axes.crashes d.crashed →
        Survey.ExplorationLuminous.PerpetualGoalWithCrashes e.conf
          (fun t r => r ∉ d.crashed ∨ d.crashAt r > t)
    | .both =>
      Problems.BothGoals (Survey.ObliviousExploration.TerminatingGoal e.conf)
        (Survey.ExplorationLuminous.PerpetualGoal e.conf)
    | .exclusivePerpetual => False
  | .obliviousExploration =>
    match kind with
    | .terminating => Survey.ObliviousExploration.TerminatingGoal e.conf
    | .exclusivePerpetual =>
      Survey.ObliviousExploration.ExclusivePerpetualGoal e.conf (runExclusive e)
    | .both => Survey.ObliviousExploration.BothGoal e.conf (runExclusive e)
    | .perpetual => False
  | .ringDeployment => False

/-- The **task** of a variant: the program runs with its own team, from the start
configuration of the variant's start policy (S5) -- the program's placement when
the start is designated, the adversary's otherwise -- and *every* execution the
environment allows meets the goal of the family.

The team is the one of the program (`alg.program.robots`). -/
def graphTask (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    (alg : GraphRobotAlgorithm) (w : GraphRobotInstance) : Prop :=
  ∀ e : GraphRobotProgram.Run alg.program w.n w.hn (axes.visibility.range),
    e.conf 0 = alg.program.startConfig axes.start w (axes.visibility.range) →
    graphEnv axes e →
      Scheduler.holdsRun axes.scheduler e → graphGoal axes family kind e

/-- The **model** of the robots on a ring: the model of the two families
`exploration-luminous` and `oblivious-exploration`.

The **team** is `0`: the number of robots is a measure of the *algorithm*
(`agents`), and no instance of the family fixes it.  The framework's `team` is
a function of the instance, and the instances of this family say nothing about
the robots that walk on the ring, so the value is the one that says so.

The **time** measure is `0`: the framework's time is a function of the algorithm
and the instance, while the survey's time measures (the number of rounds, the
total number of moves) are properties of an execution.  The round bound of a
result is a *precondition* of its obligation, not part of the model
(`DESIGN.md`). -/
def graphModel (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    GraphRobotModel where
  World := GraphRobotInstance
  Algo := { alg : GraphRobotAlgorithm // alg.Admissible axes }
  goal alg w := graphTask axes family kind alg.1 w
  Solves alg w := graphTask axes family kind alg.1 w
  team _ := 0
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := axes.start.ok (w.start alg.1.team)

/-! ## The model of the family `oblivious-exploration` on a ring: the papers' view (S10)

The papers of the family -- [Flocchini2013Ring] (§2.1), [Lamani2010Ring] (§2),
[Devismes2013Probabilistic], [Blin2010Exclusive] -- give every robot the **whole ring**:
in its *Look* a robot reads, from its own node, the sequence of the multiplicities of the
nodes in one direction, `d_x, d_{x+1}, …, d_{x+n-1}`, and the same sequence in the other
direction; the multiplicity is **weak**: `0` (no robot), `1` (one robot) or `2` (a
*tower*, two robots or more).  The robots have **no orientation**: the view is the
*unordered* pair of the two readings, and when the two readings are equal (the robot is
on an axis of symmetry) the **adversary** chooses the edge a moving robot takes.

The model below is that view, written the way the engine of `Common/Round.lean` wants it:

* the **view** of a robot is one reading, `x ↦ d_{p + ε x}` for `x : ZMod n`, where `p`
  is the node of the robot and `ε ∈ {1, -1}` is the **orientation the adversary chooses**
  for that robot in that round (`Adv := Fin k → Bool`).  The two orientations give the
  two readings of the papers (`obliviousRingSystem_look_flip`), so a program sees the
  unordered pair in an order the adversary chooses;
* the **action** is to stay, or to step `forward` (to `p + ε`, the first node of the
  reading) or `backward` (to `p - ε`).  So a robot with a symmetric view that decides
  to move goes where the adversary sends it, as in the papers;
* the multiplicity is read through the **multiplicity axis** (`multiplicityReading`):
  the papers' weak detection is `min c 2`; the variants of the family carry
  `multiplicity := .weak` (the generator's table `GRAPHROBOT_OVERRIDES`);
* the robots are **oblivious**: no state (`Unit`) and no light (`Unit`), so the measure
  `colours` is `1` and the memory is `0` bits;
* the **start** is part of the task, not of the instance: the task quantifies over every
  start that the variant's start policy allows (`ObliviousRingProgram.StartOk`: every
  start without towers for `towerFree`, the program's own placement for `designated`).
  This is what the papers' "from every initial configuration without towers" says, and
  it keeps the per-instance lower bounds of the Framework (`Needs`, `NeedsOmegaEach`) at
  the papers' strength: an instance is a ring, and an algorithm fails on it when it fails
  from *some* tower-free start;
* the model **admits** an algorithm on a ring when its team has at least one robot and
  fewer robots than nodes (`0 < k < n`), the papers' standing assumption: a team of `n`
  robots without towers covers the ring at time `0`, and a larger one has no tower-free
  start at all, so both would meet the goal for nothing.

The visibility field of the axes is **not read** by this model: the robots of the
papers see the whole ring, whatever range the axes record. -/

-- `multiplicityReading`, `obliviousRingSystem` and its two lemmas, `ObliviousRingProgram.toAlgorithm`
-- and `ObliviousRingProgram.Run` are in `Assumptions/Model/Topology/RingWholeView/System.lean`
-- (moved verbatim on 13 Nov 2026).

/-- The **starts a start policy allows** (S5, S10): the program's own placement when the
start is designated, every placement without towers for `towerFree`, every placement for
`arbitrary`. -/
def ObliviousRingProgram.StartOk (p : ObliviousRingProgram) (s : StartPolicy)
    (w : ObliviousRingInstance) (pos : Fin p.robots → ZMod w.n) : Prop :=
  match s with
  | .designated => pos = p.initPos w.n w.hn
  | .towerFree => Function.Injective pos
  | .arbitrary => True

/-- The **environment** of a run of the oblivious robots: with a common chirality the
adversary gives every robot the orientation `+1`; with exclusive robots no two robots
share a node; and the faults the axes allow, with the budget of the variant
(`axes.crashes`), as in `graphEnv`. -/
def obliviousRingEnv (axes : GraphRobotAxes) {p : ObliviousRingProgram} {n : ℕ}
    {d : Multiplicity} (e : ObliviousRingProgram.Run p n d) : Prop :=
  (axes.chirality = .common → ∀ t i, e.adv t i = true) ∧
    (axes.exclusivity = .exclusive →
      ∀ (t : ℕ) (i j : Fin p.robots), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1) ∧
    (axes.faults = .none → NoFaults e) ∧
    (axes.faults = .crash → CrashFaults axes.crashes e) ∧
    (axes.faults = .weakByzantine → Byzantine axes.crashes e) ∧
    (axes.faults = .strongByzantine → Byzantine axes.crashes e)

/-- The **goal** of the family `oblivious-exploration`, read on a run: the goals of
`Survey/ObliviousExploration/Goal.lean`, as `graphGoal` reads them. -/
def obliviousRingGoal (kind : GoalKind) {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : RelaxedExecution sys alg) : Prop :=
  match kind with
  | .terminating => Survey.ObliviousExploration.TerminatingGoal e.conf
  | .exclusivePerpetual =>
    Survey.ObliviousExploration.ExclusivePerpetualGoal e.conf (runExclusive e)
  | .both => Survey.ObliviousExploration.BothGoal e.conf (runExclusive e)
  | .perpetual => False

/-- The **task** of a variant of the family on a ring: from **every** start the variant's
start policy allows, every run the environment and the scheduler allow meets the goal.
The view is the papers' one (`obliviousRingSystem`), with the multiplicity detection of
the axes. -/
def obliviousRingTask (axes : GraphRobotAxes) (kind : GoalKind) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) : Prop :=
  ∀ pos : Fin p.robots → ZMod w.n, p.StartOk axes.start w pos →
    ∀ e : ObliviousRingProgram.Run p w.n axes.multiplicity,
      e.conf 0 = initialConfiguration (obliviousRingSystem w.n p.robots axes.multiplicity)
        (p.toAlgorithm w.n axes.multiplicity) pos →
      obliviousRingEnv axes e → Scheduler.holdsRun axes.scheduler e → obliviousRingGoal kind e

/-- **The model of the family `oblivious-exploration` on a ring** (S10): the papers' view,
the start of the start policy quantified in the task, and the team a measure of the
algorithm, admitted on the rings with more nodes than robots. -/
def obliviousRingModel (axes : GraphRobotAxes) (kind : GoalKind) : GraphRobotModel where
  World := ObliviousRingInstance
  Algo := ObliviousRingProgram
  goal p w := obliviousRingTask axes kind p w
  Solves p w := obliviousRingTask axes kind p w
  team _ := 0
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents p := p.robots
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0
  admits p w := 0 < p.robots ∧ p.robots < w.n

/-- **A fully synchronous execution satisfies every scheduler but the sequential one**
(S10, part (c)): its schedule is fully synchronous, hence semi-synchronous, and fair, so
the execution is the trace of a fair asynchronous execution (`AsyncRun.of_fair`).  This is
the inclusion "FSYNC executions are SSYNC and ASYNC executions" that lets an impossibility
proved against synchronous adversaries transfer to the variants. -/
theorem Scheduler.holdsRun_of_fsync {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (s : Scheduler) (hs : s ≠ .sequential)
    (e : Execution sys alg) (h : IsFSync e.sched) : s.holdsRun e.toRelaxed := by
  have hfair : e.sched.Fair := fun a t => ⟨t, le_rfl, by rw [h t]; trivial⟩
  cases s with
  | fsync => exact h
  | ssync => exact h.isSSync
  | sequential => exact absurd rfl hs
  | async => exact ⟨hfair, fun _ => AsyncRun.of_fair e hfair⟩

/-- **The schedule of a run is fair**, under every value of the scheduler axis. -/
theorem Scheduler.holdsRun_fair {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} {alg : Algorithm sys S} (s : Scheduler) (e : RelaxedExecution sys alg)
    (h : s.holdsRun e) : e.sched.Fair := by
  cases s with
  | fsync => exact fun a t => ⟨t, le_rfl, by rw [show e.sched t = Set.univ from h t]; trivial⟩
  | ssync => exact h.2
  | sequential => exact h.2
  | async => exact h.1

-- `emptyCrashData` and `Execution.faultsOk` are in `Assumptions/Model/Faults.lean` (moved verbatim
-- on 13 Nov 2026).

/-- The **program that does nothing**, with one robot. -/
@[reducible] def idleRingProgram : ObliviousRingProgram where
  robots := 1
  initPos := fun _ _ _ => 0
  compute := fun _ _ => .stay

/-- The ring of three nodes. -/
def obliviousRingInstance3 : ObliviousRingInstance := ⟨3, le_rfl⟩

/-- The **execution of the idle program** on the ring of three nodes: the robot stands on
the node `0` for ever, every round is fully synchronous, and every orientation is `+1`. -/
def idleRingExec (d : Multiplicity) :
    Common.Execution (obliviousRingSystem 3 idleRingProgram.robots d)
      (idleRingProgram.toAlgorithm 3 d) where
  conf := fun _ _ => (((0 : ZMod 3), ()), ())
  sched := fun _ => Set.univ
  adv := fun _ _ => true
  step_eq := by
    intro t
    funext i
    simp [step, obliviousRingSystem, idleRingProgram, ObliviousRingProgram.toAlgorithm]

/-- The idle execution satisfies the constraint of **every** scheduler: with one robot the
fully synchronous schedule is also sequential. -/
theorem idleRingExec_sched (s : Scheduler) (d : Multiplicity) :
    s.holdsRun (idleRingExec d).toRelaxed := by
  haveI : Nonempty (Fin idleRingProgram.robots) := ⟨⟨0, by decide⟩⟩
  by_cases hs : s = .sequential
  · subst hs
    refine ⟨fun t => ⟨⟨0, by decide⟩, ?_⟩, fun a t => ⟨t, le_rfl, Set.mem_univ _⟩⟩
    ext x
    exact ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => Set.mem_univ _⟩
  · exact Scheduler.holdsRun_of_fsync s hs (idleRingExec d) (fun _ => rfl)

/-- **The goal fails for the program that does nothing**: on the ring of three nodes the
node `1` is never visited, whatever the axes. -/
theorem obliviousRingTask_idle_fails (axes : GraphRobotAxes) (kind : GoalKind) :
    ¬ obliviousRingTask axes kind idleRingProgram obliviousRingInstance3 := by
  intro h
  have hstart : idleRingProgram.StartOk axes.start obliviousRingInstance3 (fun _ => 0) := by
    unfold ObliviousRingProgram.StartOk
    cases axes.start
    · rfl
    · exact fun a b _ => Subsingleton.elim a b
    · trivial
  have hf := (idleRingExec axes.multiplicity).faultsOk axes.crashes
  have henv : obliviousRingEnv axes (idleRingExec axes.multiplicity).toRelaxed :=
    ⟨fun _ _ _ => rfl, fun _ t i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => hf.1, fun _ => hf.2.1, fun _ => hf.2.2, fun _ => hf.2.2⟩
  have hgoal := h (fun _ => 0) hstart (idleRingExec axes.multiplicity).toRelaxed
    (by funext i; rfl) henv (idleRingExec_sched axes.scheduler axes.multiplicity)
  have hne : ∀ t r, ((idleRingExec axes.multiplicity).conf t r).1.1 ≠ (1 : ZMod 3) := by
    intro t r
    show (0 : ZMod 3) ≠ 1
    decide
  have hterm : ¬ Survey.ObliviousExploration.TerminatingGoal
      (idleRingExec axes.multiplicity).toRelaxed.conf := by
    rintro ⟨hexpl, -⟩
    obtain ⟨t, r, hr⟩ := hexpl (1 : ZMod 3)
    exact hne t r hr
  cases kind with
  | terminating => exact hterm hgoal
  | both => exact hterm hgoal.1
  | perpetual => exact hgoal
  | exclusivePerpetual =>
    obtain ⟨hinf, -⟩ := hgoal
    obtain ⟨t', -, hr⟩ := hinf ⟨0, by decide⟩ (1 : ZMod 3) 0
    exact hne t' ⟨0, by decide⟩ hr

end MobilityMatters.Assemble.GraphRobots
