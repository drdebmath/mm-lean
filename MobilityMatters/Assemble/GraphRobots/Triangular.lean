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
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Triangular.Base

@[expose] public section

/-!
# The luminous robots on graphs: The robots on a triangular grid (`triModel`)

Split from `Assemble/GraphRobots.lean` on 12 Nov 2026, verbatim and in the same namespace (the
full names are unchanged); `Assemble/GraphRobots.lean` is the assembler and imports every part.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The model of the robots on a triangular grid

The **triangular grid** with `a` columns of `b` nodes is the graph `Graphs.triGraph a b`
of `Graphs/TriangularGrid.lean`: the rectangle enclosed triangular grid of
[Das2025Triangular], every inner node having six neighbours.  The visibility `φ` is
its graph distance.  The robots see through *local frames* -- the twelve symmetries of
the hexagon (`Graphs.TriFrame`), the six rotations when the robots agree on the
chirality -- and they name the nodes by their displacement from their own node
(`Graphs.triView`).  The frames are not symmetries of the finite grid: the view is
egocentric.

The model of a variant whose topology is `triangular` is the model built here: the
instances are triangular grids, the programs are programs on triangular grids, and the
environment reads the frames from the chirality axis. -/

/-- An algorithm on a triangular grid is **admissible** for the axes when it respects
the memory axis, as the algorithms on a ring do. -/
def TriRobotAlgorithm.Admissible (axes : GraphRobotAxes) (alg : TriRobotAlgorithm) : Prop :=
  (axes.memory = .none → alg.colours = 1 ∧ alg.states = 1) ∧
    (axes.memory = .both → 1 ≤ alg.colours) ∧
    -- the light is the robot's only memory (defect queue item 28, 12 Nov 2026)
    alg.states = 1

/-- The **start configuration** of a program on a triangular grid instance, under a
start policy (S5). -/
noncomputable def TriRobotProgram.startConfig (p : TriRobotProgram c K) (s : StartPolicy)
    (w : TriRobotInstance) (φ : ℕ) :
    Configuration (triSystem w.a w.b φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (triSystem w.a w.b φ (Fin c) p.robots) (p.toAlgorithm w.a w.b φ)
    (s.pick (p.initPos w.a w.b w.ha w.hb) (w.start p.robots))

/-- The **environment** of an execution on a triangular grid: the frames the chirality
axis allows -- the six rotations of the hexagon, when the robots agree on the
chirality -- the exclusivity of the configurations, and the faults the axes allow.
The adversary chooses a frame for every robot in every round (*self-inconsistent*
robots, [Darwich2023Torus], §2); under `frameConsistency = .perRobot` each robot keeps the
mirror bit of its first frame. -/
def triEnv (axes : GraphRobotAxes) {c K : ℕ} {p : TriRobotProgram c K}
    {a b : ℕ} {ha : 3 ≤ a} {hb : 3 ≤ b} {φ : ℕ}
    (e : TriRobotProgram.Run p a b ha hb φ) : Prop :=
  (∀ t i, axes.chirality = .common → Graphs.TriFrame.Oriented (e.adv t i)) ∧
    (axes.exclusivity = .exclusive →
      ∀ (t : ℕ) (i j : Fin p.robots), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1) ∧
    (axes.faults = .none → NoFaults e) ∧
    (axes.faults = .crash → CrashFaults axes.crashes e) ∧
    (axes.faults = .weakByzantine → Byzantine axes.crashes e) ∧
    (axes.faults = .strongByzantine → Byzantine axes.crashes e) ∧
    (axes.frameConsistency = .perRobot → ∀ t i, (e.adv t i).mirror = (e.adv 0 i).mirror)

/-- The **goal** of the two exploration families on a triangular grid, read on an
execution: the goals of `Survey/ExplorationLuminous/Goal.lean` and of
`Survey/ObliviousExploration/Goal.lean`, as for the rings. -/
def triGoal (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    {c K : ℕ} {p : TriRobotProgram c K} {a b : ℕ} {ha : 3 ≤ a} {hb : 3 ≤ b} {φ : ℕ}
    (e : TriRobotProgram.Run p a b ha hb φ) : Prop :=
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

/-- The **task** of a variant on a triangular grid: the program runs with its own team,
from the start configuration of the variant's start policy (S5), and *every* execution
the environment allows meets the goal of the family. -/
def triTask (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    (alg : TriRobotAlgorithm) (w : TriRobotInstance) : Prop :=
  ∀ e : TriRobotProgram.Run alg.program w.a w.b w.ha w.hb (axes.visibility.range),
    e.conf 0 = alg.program.startConfig axes.start w (axes.visibility.range) →
    triEnv axes e →
      Scheduler.holdsRun axes.scheduler e → triGoal axes family kind e

/-- The **model of the robots on a triangular grid**: the model of the two exploration
families when the topology of the variant is a triangular grid.  The size of an instance
is its number of nodes `a * b`, its number of edges `a (b - 1) + (a - 1) (2 b - 1)` (the
vertical edges, and `2 b - 1` edges between two adjacent columns), and its degree is
`6`: the grid has at least three columns of at least three nodes, so some node has six
neighbours and none has more. -/
def triModel (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    GraphRobotModel where
  World := TriRobotInstance
  Algo := { alg : TriRobotAlgorithm // alg.Admissible axes }
  goal alg w := triTask axes family kind alg.1 w
  Solves alg w := triTask axes family kind alg.1 w
  team w := 0
  size w := w.a * w.b
  edges w := w.a * (w.b - 1) + (w.a - 1) * (2 * w.b - 1)
  degree _ := 6
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := axes.start.ok (w.start alg.1.team)

end MobilityMatters.Assemble.GraphRobots
