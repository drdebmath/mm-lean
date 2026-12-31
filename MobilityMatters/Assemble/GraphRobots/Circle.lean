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
# The luminous robots on graphs: The robots on a circle (the family `ring-deployment`, `circleModel`)

Split from `Assemble/GraphRobots.lean` on 12 Nov 2026, verbatim and in the same namespace (the
full names are unchanged); `Assemble/GraphRobots.lean` is the assembler and imports every part.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The model of the robots on a circle (the family `ring-deployment`) -/

/-- The **view** of a robot on the circle: the robots it sees, and their
positions. -/
abbrev CircleView (L : ℝ) (n : ℕ) := Finset (Fin n) × (Fin n → AddCircle L)

/-- An **instance** of the family `ring-deployment`: a circle of length `L`, and
the **initial configuration** the adversary chooses.

The deployment of the survey is from an **arbitrary** configuration: the
adversary places the robots, and the program must cope with every placement the
instance admits ([Flocchini2008Deployment], §3: the robots are initially
distributed arbitrarily on the ring).  The start is therefore part of the
*instance*, and not of the program: the program of this family does not choose
it.  (A variant that *designated* the start would give the program an
`initPos`, as the programs of the rings do.)

As for the rings, the instance says nothing about the team of robots: the
number of robots is a measure of the *algorithm*.  The placement is therefore
given for every team, and the task reads the one of the team of the algorithm. -/
structure CircleInstance where
  /-- the length of the circle -/
  L : ℝ
  /-- the circle is not degenerate -/
  hL : 0 < L
  /-- the **initial configuration** the adversary chooses: the point every robot
  of a team of `k` robots starts on. -/
  start : ∀ (k : ℕ), Fin k → AddCircle L

/-- A **program** of the robots on a circle, with `c` colours and `K` states:
the Look–Compute–Move program every robot runs.  The action is the distance the
robot travels **clockwise** -- the circle is *oriented*, which is what the
`frames = chirality` value of the family gives
([Flocchini2008Deployment], §3).

The program does **not** choose the start: the deployment of the family is from
an arbitrary configuration, and the start is part of the instance
(`CircleInstance.start`). -/
structure CircleProgram (c K : ℕ) where
  /-- the number of robots the program uses -- the measure `k` -/
  robots : ℕ
  /-- the internal state before the first round -/
  init : Fin K
  /-- the colour a robot shows before its first Compute -/
  initLight : Fin c
  /-- the *Compute* phase: the new state, the new colour and the distance the
      robot travels clockwise -/
  compute : ∀ (L : ℝ) (n : ℕ), Fin K → CircleView L n → Fin K × Fin c × ℝ
  /-- the states of a robot that has stopped for good -/
  stopped : Fin K → Prop
  /-- a stopped robot does not move and keeps its state -/
  staysWhenStopped : ∀ (L : ℝ) (n : ℕ) (s : Fin K) (v : CircleView L n),
    stopped s → (compute L n s v).1 = s ∧ (compute L n s v).2.2 = 0

/-- An **algorithm** of the family `ring-deployment`. -/
structure CircleAlgorithm where
  /-- the number of colours of the light -/
  colours : ℕ
  /-- the number of states of a robot -/
  states : ℕ
  /-- the program -/
  program : CircleProgram colours states

/-- The **team** of an algorithm of the family `ring-deployment`: the number of
robots it uses.  It is a measure of the *algorithm*, and not of the instance. -/
def CircleAlgorithm.team (alg : CircleAlgorithm) : ℕ := alg.program.robots

/-- An algorithm of the family `ring-deployment` is admissible for the axes
when it respects the memory axis, as the algorithms on a ring do. -/
def CircleAlgorithm.Admissible (axes : GraphRobotAxes) (alg : CircleAlgorithm) : Prop :=
  (axes.memory = .none → alg.colours = 1 ∧ alg.states = 1) ∧
    (axes.memory = .both → 1 ≤ alg.colours) ∧
    -- the light is the robot's only memory (defect queue item 28, 12 Nov 2026)
    alg.states = 1

/-- The **system** of the robots on a circle: the positions are points of the
circle, the view is what the robot sees of the others, and the move is a
displacement **clockwise**.

The circle is the ring of the family `ring-deployment`; its Look–Compute–Move
system is still missing from `MobilityMatters/Plane/LCM.lean` (the goal file of
the family says so), so the small system above is built here. -/
def circleSystem (L : ℝ) (n : ℕ) (C : Type*) : System (Fin n) where
  Pos := AddCircle L
  Light := C
  Snap := CircleView L n
  Act := ℝ
  Adv := Unit
  look := fun _ c _ => (Finset.univ, fun j => (c j).1)
  move := fun _ c i δ => (c i).1 + ((δ : ℝ) : AddCircle L)

/-- The **algorithm** a program gives on a circle.  The team of the execution
is the team of the program. -/
def CircleProgram.toAlgorithm (p : CircleProgram c K) (L : ℝ) :
    Algorithm (circleSystem L p.robots (Fin c)) (Fin K) where
  init := p.init
  initLight := p.initLight
  compute := fun s v => p.compute L p.robots s v

/-- The **execution** of a program on a circle. -/
abbrev CircleProgram.Execution (p : CircleProgram c K) (L : ℝ) : Type :=
  Common.Execution (circleSystem L p.robots (Fin c)) (p.toAlgorithm L)

/-- The **initial configuration** of an instance: every robot of the team of the
algorithm stands on the point the instance gives it, with the initial colour
and the initial state of the program.  The placement is the one of the
*adversary*, and not the one of the program. -/
def CircleInstance.initialConf (alg : CircleAlgorithm) (w : CircleInstance) :
    Configuration (circleSystem w.L alg.program.robots (Fin alg.colours)) (Fin alg.states) :=
  initialConfiguration (circleSystem w.L alg.program.robots (Fin alg.colours))
    (alg.program.toAlgorithm w.L) (w.start alg.program.robots)

/-- The **goal** of the family `ring-deployment`: the survey's own
`Survey/RingDeployment/Goal.lean`, read on the positions of an execution: the
robots stand at equal distance `d = L/n` from their neighbours and stop
([Flocchini2008Deployment], §3).  The hypothesis `hpos` says that the positions
of the system are points of the circle; for the circle's own system it holds by
definition. -/
def circleGoal {n : ℕ} {S : Type*} {sys : System (Fin n)} {alg : Algorithm sys S}
    (e : Execution sys alg) (L : ℝ) (hpos : sys.Pos = AddCircle L) : Prop :=
  Survey.RingDeployment.Goal L (fun t i => cast hpos ((e.conf t i).1.1))

/-- The **task** of the family `ring-deployment`: the program runs with its own
team, from the initial configuration **the instance** gives -- the adversary
places the robots -- and *every* execution meets the goal.

The program does not choose the start: the deployment of the survey is from an
arbitrary configuration, so the task is about the executions that start at the
placement of the instance. -/
def circleTask (axes : GraphRobotAxes) (alg : CircleAlgorithm) (w : CircleInstance) : Prop :=
  ∀ e : CircleProgram.Execution alg.program w.L,
    e.conf 0 = w.initialConf alg →
    Scheduler.holds axes.scheduler e →
      circleGoal e w.L rfl


/-- The **model of the robots on a circle**: the model of the family
`ring-deployment`.  The number of colours is the measure of the family
(`Survey/RingDeployment/Goal.lean`): the oblivious robots of the standard variant
carry no light, and their colour measure is `0`.

The **team** is `0`, as for the rings: the number of robots is a measure of the
*algorithm*.  The **size** and the **number of edges** are `0` as well: a
circle is a continuum, it has no nodes and no edges, and its size is its
length `L` -- a real number, which the framework's natural measures cannot
hold. -/
def circleModel (axes : GraphRobotAxes) : GraphRobotModel where
  World := CircleInstance
  Algo := { alg : CircleAlgorithm // alg.Admissible axes }
  goal alg w := circleTask axes alg.1 w
  Solves alg w := circleTask axes alg.1 w
  team _ := 0
  size _ := 0
  edges _ := 0
  degree _ := 2
  agents alg := alg.1.team
  colours alg := Survey.RingDeployment.Colours (LightAccess.toPlane axes.memory) alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  -- the program of the circle has no placement of its own: the start is always
  -- the instance's (the adversary's), constrained by the policy of the variant
  admits alg w := axes.start.ok (w.start alg.1.team)

end MobilityMatters.Assemble.GraphRobots
