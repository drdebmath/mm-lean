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
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Grid.Base

@[expose] public section

/-!
# The luminous robots on graphs: The robots on a grid (`gridModel`)

Split from `Assemble/GraphRobots.lean` on 12 Nov 2026, verbatim and in the same namespace (the
full names are unchanged); `Assemble/GraphRobots.lean` is the assembler and imports every part.
Since 13 Nov 2026 the declarations that read no axis (the grid, its instances, programs,
algorithms, system, executions) are in `Assumptions/Model/Topology/Grid/Base.lean`.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-- An algorithm on a grid is **admissible** for the axes when it respects the
memory axis, as the algorithms on a ring do. -/
def GridRobotAlgorithm.Admissible (axes : GraphRobotAxes) (alg : GridRobotAlgorithm) : Prop :=
  (axes.memory = .none → alg.colours = 1 ∧ alg.states = 1) ∧
    (axes.memory = .both → 1 ≤ alg.colours) ∧
    -- the light is the robot's only memory (defect queue item 28, 12 Nov 2026)
    alg.states = 1

/-- The **start configuration** of a program on a grid instance, under a start
policy (S5). -/
def GridRobotProgram.startConfig (p : GridRobotProgram c K) (s : StartPolicy)
    (w : GridRobotInstance) (φ : ℕ) :
    Configuration (gridSystem w.a w.b φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (gridSystem w.a w.b φ (Fin c) p.robots) (p.toAlgorithm w.a w.b φ)
    (s.pick (p.initPos w.a w.b w.ha w.hb) (w.start p.robots))

/-- The **environment** of an execution on a grid: the frames the chirality axis
allows -- the rotations of the grid, when the robots agree on the chirality --
the exclusivity of the configurations, and the faults the axes allow. -/
def gridEnv (axes : GraphRobotAxes) {c K : ℕ} {p : GridRobotProgram c K}
    {a b : ℕ} {ha : 1 ≤ a} {hb : 1 ≤ b} {φ : ℕ}
    (e : GridRobotProgram.Run p a b ha hb φ) : Prop :=
  (∀ t i, axes.chirality = .common → e.adv t i ∈ Graphs.GridChirality.Allowed a b .common) ∧
    (axes.exclusivity = .exclusive →
      ∀ (t : ℕ) (i j : Fin p.robots), i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1) ∧
    (axes.faults = .none → NoFaults e) ∧
    (axes.faults = .crash → CrashFaults axes.crashes e) ∧
    (axes.faults = .weakByzantine → Byzantine axes.crashes e) ∧
    (axes.faults = .strongByzantine → Byzantine axes.crashes e)

/-- The **goal** of the two exploration families on a grid, read on an
execution: the goals of `Survey/ExplorationLuminous/Goal.lean` and of
`Survey/ObliviousExploration/Goal.lean`, as for the rings. -/
def gridGoal (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    {c K : ℕ} {p : GridRobotProgram c K} {a b : ℕ} {ha : 1 ≤ a} {hb : 1 ≤ b} {φ : ℕ}
    (e : GridRobotProgram.Run p a b ha hb φ) : Prop :=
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

/-- The **task** of a variant on a grid: the program runs with its own team,
from the start configuration of the variant's start policy (S5), and *every* execution the
environment allows meets the goal of the family. -/
def gridTask (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    (alg : GridRobotAlgorithm) (w : GridRobotInstance) : Prop :=
  ∀ e : GridRobotProgram.Run alg.program w.a w.b w.ha w.hb (axes.visibility.range),
    e.conf 0 = alg.program.startConfig axes.start w (axes.visibility.range) →
    gridEnv axes e →
      Scheduler.holdsRun axes.scheduler e → gridGoal axes family kind e

/-- The **model of the robots on a grid**: the model of the two exploration
families when the topology of the variant is a grid. -/
def gridModel (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    GraphRobotModel where
  World := GridRobotInstance
  Algo := { alg : GridRobotAlgorithm // alg.Admissible axes }
  goal alg w := gridTask axes family kind alg.1 w
  Solves alg w := gridTask axes family kind alg.1 w
  team w := 0
  size w := w.a * w.b
  edges w := w.a * (w.b - 1) + w.b * (w.a - 1)
  degree w := if w.a ≤ 2 ∧ w.b ≤ 2 then 2 else if w.a ≤ 2 ∨ w.b ≤ 2 then 3 else 4
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := axes.start.ok (w.start alg.1.team)

end MobilityMatters.Assemble.GraphRobots
