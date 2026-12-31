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

@[expose] public section

/-!
# The luminous robots on graphs: The robots on a torus (`torusModel`)

Split from `Assemble/GraphRobots.lean` on 12 Nov 2026, verbatim and in the same namespace (the
full names are unchanged); `Assemble/GraphRobots.lean` is the assembler and imports every part.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The model of the robots on a torus

The **torus** with sides `m` and `n` is the graph `torusGraph m n` of
`Graphs/Topology.lean`.  It has a distance -- the sum of the two ring
distances (`Graphs.torusDist`), a hop distance of the torus
(`Graphs.torusDist_isHopDistance`) -- and a group of frames -- the translations
and the reflections (`Graphs.torusTranslations`), the translations being the
frames the adversary may use when the robots agree on the chirality
(`Graphs.TorusChirality.Allowed`).

The model of a variant whose topology is `torus` is the model built here. -/

/-- The **instance** of `NeZero` for a side of a torus: the sides of a torus are
at least three, so they are not zero. -/
theorem torusNeZero (m : ℕ) (hm : 3 ≤ m) : NeZero m := ⟨by omega⟩

/-- An **instance** of the two exploration families on a torus: a torus with
sides `m` and `n`.  As for the rings, the instance says nothing about the team
of robots. -/
structure TorusRobotInstance where
  /-- the first side of the torus -/
  m : ℕ
  /-- the second side of the torus -/
  n : ℕ
  /-- the first side has at least three nodes -/
  hm : 3 ≤ m
  /-- the second side has at least three nodes -/
  hn : 3 ≤ n
  /-- the **placement** the adversary chooses for a team of every size (read when
  the start policy is not `designated`, S5) -/
  start : ∀ (k : ℕ), Fin k → Fin m × Fin n

/-- A **program** of the robots on a torus, with `c` colours and `K` states: the
Look–Compute–Move program every robot runs, for every torus, as the survey's
algorithms are uniform. -/
structure TorusRobotProgram (c K : ℕ) where
  /-- the number of robots the program uses -- the measure `k` -/
  robots : ℕ
  /-- the **initial configuration** the program prescribes -/
  initPos : ∀ (m n : ℕ), 3 ≤ m → 3 ≤ n → Fin robots → Fin m × Fin n
  /-- the internal state before the first round -/
  init : Fin K
  /-- the colour a robot shows before its first Compute -/
  initLight : Fin c
  /-- the *Compute* phase -/
  compute : ∀ (m n : ℕ), Fin K → Graphs.HopView (Fin m × Fin n) (Fin c) →
    Fin K × Fin c × Graphs.RobotAct (Fin m × Fin n)
  /-- the states of a robot that has stopped for good -/
  stopped : Fin K → Prop
  /-- a stopped robot does not move and keeps its state -/
  staysWhenStopped : ∀ (m n : ℕ) (s : Fin K) (v : Graphs.HopView (Fin m × Fin n) (Fin c)),
    stopped s → (compute m n s v).1 = s ∧ (compute m n s v).2.2 = .stay

/-- An **algorithm** of the two exploration families on a torus. -/
structure TorusRobotAlgorithm where
  /-- the number of colours of the light -/
  colours : ℕ
  /-- the number of states of a robot -/
  states : ℕ
  /-- the program -/
  program : TorusRobotProgram colours states

/-- The **team** of an algorithm on a torus: the number of robots it uses. -/
def TorusRobotAlgorithm.team (alg : TorusRobotAlgorithm) : ℕ := alg.program.robots

/-- An algorithm on a torus is **admissible** for the axes when it respects the
memory axis, as the algorithms on a ring do. -/
def TorusRobotAlgorithm.Admissible (axes : GraphRobotAxes) (alg : TorusRobotAlgorithm) : Prop :=
  (axes.memory = .none → alg.colours = 1 ∧ alg.states = 1) ∧
    (axes.memory = .both → 1 ≤ alg.colours) ∧
    -- the light is the robot's only memory (defect queue item 28, 12 Nov 2026)
    alg.states = 1

/-- The **system** of the robots on a torus with sides `m` and `n`. -/
def torusSystem (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (φ : ℕ) (C : Type*) (k : ℕ) :
    System (Fin k) :=
  letI : NeZero m := torusNeZero m hm
  letI : NeZero n := torusNeZero n hn
  Graphs.robotSystem (Graphs.torusGraph m n)
    (Graphs.torusDist_isHopDistance (by omega) (by omega)) φ C (Fin k)

/-- The **algorithm** a program gives on a torus with sides `m` and `n`. -/
def TorusRobotProgram.toAlgorithm (p : TorusRobotProgram c K) (m n : ℕ) (hm : 3 ≤ m)
    (hn : 3 ≤ n) (φ : ℕ) : Algorithm (torusSystem m n hm hn φ (Fin c) p.robots) (Fin K) where
  init := p.init
  initLight := p.initLight
  compute := fun s v => p.compute m n s v

/-- The **initial configuration** a program prescribes on a torus. -/
def TorusRobotProgram.initialConfig (p : TorusRobotProgram c K) (m n : ℕ) (hm : 3 ≤ m)
    (hn : 3 ≤ n) (φ : ℕ) :
    Configuration (torusSystem m n hm hn φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (torusSystem m n hm hn φ (Fin c) p.robots)
    (p.toAlgorithm m n hm hn φ) (p.initPos m n hm hn)

/-- The **start configuration** of a program on a torus instance, under a start
policy (S5). -/
def TorusRobotProgram.startConfig (p : TorusRobotProgram c K) (s : StartPolicy)
    (w : TorusRobotInstance) (φ : ℕ) :
    Configuration (torusSystem w.m w.n w.hm w.hn φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (torusSystem w.m w.n w.hm w.hn φ (Fin c) p.robots)
    (p.toAlgorithm w.m w.n w.hm w.hn φ)
    (s.pick (p.initPos w.m w.n w.hm w.hn) (w.start p.robots))

/-- The **execution** of a program on a torus with sides `m` and `n`. -/
abbrev TorusRobotProgram.Execution (p : TorusRobotProgram c K) (m n : ℕ) (hm : 3 ≤ m)
    (hn : 3 ≤ n) (φ : ℕ) : Type :=
  Common.Execution (torusSystem m n hm hn φ (Fin c) p.robots) (p.toAlgorithm m n hm hn φ)

/-- A **run** of a program on a torus (S1): a relaxed execution. -/
abbrev TorusRobotProgram.Run (p : TorusRobotProgram c K) (m n : ℕ) (hm : 3 ≤ m)
    (hn : 3 ≤ n) (φ : ℕ) : Type :=
  RelaxedExecution (torusSystem m n hm hn φ (Fin c) p.robots) (p.toAlgorithm m n hm hn φ)

/-- The **environment** of an execution on a torus: the frames the chirality
axis allows -- the translations of the torus, when the robots agree on the
chirality -- the exclusivity of the configurations, and the faults the axes
allow. -/
def torusEnv (axes : GraphRobotAxes) {c K : ℕ} {p : TorusRobotProgram c K}
    {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} {φ : ℕ}
    (e : TorusRobotProgram.Run p m n hm hn φ) : Prop :=
  letI : NeZero m := torusNeZero m hm
  letI : NeZero n := torusNeZero n hn
  (∀ t i, axes.chirality = .common →
      e.adv t i ∈ Graphs.TorusChirality.Allowed hm hn .common) ∧
    (axes.exclusivity = .exclusive →
      ∀ (t : ℕ) (i j : Fin p.robots), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1) ∧
    (axes.faults = .none → NoFaults e) ∧
    (axes.faults = .crash → CrashFaults axes.crashes e) ∧
    (axes.faults = .weakByzantine → Byzantine axes.crashes e) ∧
    (axes.faults = .strongByzantine → Byzantine axes.crashes e)

/-- The **goal** of the two exploration families on a torus, read on an
execution. -/
def torusGoal (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    {c K : ℕ} {p : TorusRobotProgram c K} {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} {φ : ℕ}
    (e : TorusRobotProgram.Run p m n hm hn φ) : Prop :=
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

/-- The **task** of a variant on a torus. -/
def torusTask (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    (alg : TorusRobotAlgorithm) (w : TorusRobotInstance) : Prop :=
  ∀ e : TorusRobotProgram.Run alg.program w.m w.n w.hm w.hn (axes.visibility.range),
    e.conf 0 = alg.program.startConfig axes.start w (axes.visibility.range) →
    torusEnv axes e →
      Scheduler.holdsRun axes.scheduler e → torusGoal axes family kind e

/-- The **model of the robots on a torus**: the model of the two exploration
families when the topology of the variant is a torus. -/
def torusModel (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    GraphRobotModel where
  World := TorusRobotInstance
  Algo := { alg : TorusRobotAlgorithm // alg.Admissible axes }
  goal alg w := torusTask axes family kind alg.1 w
  Solves alg w := torusTask axes family kind alg.1 w
  team w := 0
  size w := w.m * w.n
  edges w := 2 * (w.m * w.n)
  degree _ := 4
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := axes.start.ok (w.start alg.1.team)

end MobilityMatters.Assemble.GraphRobots
