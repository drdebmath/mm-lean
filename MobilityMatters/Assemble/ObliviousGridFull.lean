module

public import MobilityMatters.Assemble.GraphRobots
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView.Base

@[expose] public section

/-!
# The assembler of the oblivious grid variant, with full visibility

The survey's variant "Grids, ASYNC, terminating" (`grid`) of the family
`oblivious-exploration` is the setting of [Devismes2012Grid] (Devismes, Lamani, Petit,
Raymond, Tixeuil, *Optimal grid exploration by asynchronous oblivious robots*, SSS 2012,
arXiv:1105.2461, §2).  The generated graph-robots model gives every robot of a grid the
`φ`-hop view of the visibility axis, whose default for the family is `φ = 1`; the robots of
the paper **see the whole grid** ("In the first phase, robots observe their environment in
order to get the position of all other robots in the grid", §1; the view "is a labelled
graph isomorphic to `G`", §2).  This file assembles the model of the variant with that view.

**What is the paper's, and how it is read here.**

* **Instances**: the `(a, b)`-grids, `a, b ≥ 1` (`GridRobotInstance`, as in the graph-robots
  assembler), with the adversary's placement of a team of every size.
* **The view**: the `φ`-hop view of `Graphs/Robots.lean` with `φ = a + b`, which is more than
  the diameter `a + b - 2` of the grid, so every node is visible (`fullView_visible`) and the
  view of a node is the multiset of the robots on it (`fullView_colours`): the robot sees the
  number of robots on every node of the grid (**strong multiplicity detection**, the
  survey's default for the family; the paper's lower bounds assume it, its algorithms need
  only the weak one) and its own node, written in a frame of the grid.
* **No orientation**: the frame of a robot is chosen by the adversary, per robot and per
  round, among **all** the symmetries of the grid (the chirality axis is `none`), so a robot
  on an axis of symmetry of the configuration cannot tell the edges that look alike, and the
  adversary resolves the choice -- the paper's "worst-case decision" (§2).
* **Oblivious**: one state and one colour (the memory axis `none`, `GridRobotAlgorithm.Admissible`).
* **Scheduler**: the scheduler axis of the variant, read as in the graph-robots assembler
  (`Scheduler.holdsRun`): for `async`, a fair round schedule whose rounds are atomic and whose
  configurations are the trace of a fair asynchronous execution.  The paper proves its
  impossibilities in ATOM and its algorithms in CORDA; a round schedule with atomic rounds is
  an ATOM schedule, so an impossibility proved here holds in the paper's ATOM, and an algorithm
  of CORDA is in particular one of these executions.
* **Start**: the start policy of the variant (`towerFree` for `grid`: "every execution of `P`
  starting from a towerless configuration", §2).
* **Goal**: the goal of the family (`gridGoal`), terminating exploration for `grid`.

The model differs from `GraphRobots.gridModel` **only in the range of the view**: `φ = a + b`
instead of `axes.visibility.range`.  The visibility axis of the variant is therefore not read
by this assembler (`assemble_ignores_visibility`).

The two small grids are **not** excluded: the survey's record of the variant ("Three robots
explore any grid with at least three nodes") has no precondition that excludes them, while
[Devismes2012Grid] (Theorems 2 and 4) shows that the `(2,2)`-grid needs four robots and the
`(3,3)`-grid five.  The record is therefore false as stated; see
`Survey/ObliviousExploration/GridFull.lean`.

Since 13 Nov 2026 (stage 3 of the split by assumption) the variant's model is composed from the
files of its own assumptions (`Assumptions/Model/Topology/GridWholeView.lean`); the full view
(`fullRange`, `fullView_*`) moved verbatim to `Topology/GridWholeView/Base.lean`, and this file
stays as the **reference**: `Assemble/GraphRobots/SplitCheck.lean` proves that the composed model
is the one assembled here (`assemble_eq_gridWholeView`).
-/

namespace MobilityMatters.Assemble.ObliviousGridFull

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots

/-! ## The task and the model -/

/-- The **task** of a variant on a grid, with the full view: as `gridTask`, with the range
`a + b` in place of the range of the visibility axis. -/
def fullTask (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind)
    (alg : GridRobotAlgorithm) (w : GridRobotInstance) : Prop :=
  ∀ e : GridRobotProgram.Run alg.program w.a w.b w.ha w.hb (fullRange w.a w.b),
    e.conf 0 = alg.program.startConfig axes.start w (fullRange w.a w.b) →
    gridEnv axes e →
      Scheduler.holdsRun axes.scheduler e → gridGoal axes family kind e

/-- The **model of the robots on a grid with the full view**: `gridModel` with the task
`fullTask`. -/
def fullGridModel (axes : GraphRobotAxes) (family : GraphRobotFamily) (kind : GoalKind) :
    GraphRobotModel :=
  { gridModel axes family kind with
    goal := fun alg w => fullTask axes family kind alg.1 w
    Solves := fun alg w => fullTask axes family kind alg.1 w }

/-- **The assembled model** of a grid variant with the full view: the assumptions of the
variant (`axesToAssumptions`, as `GraphRobots.assemble`), and the model `fullGridModel`. -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal) : Model where
  assumptions := axesToAssumptions axes goal
  World := (fullGridModel axes goal.family goal.goal).World
  Algo := (fullGridModel axes goal.family goal.goal).Algo
  goal := (fullGridModel axes goal.family goal.goal).goal
  Solves := (fullGridModel axes goal.family goal.goal).Solves
  team := (fullGridModel axes goal.family goal.goal).team
  size := (fullGridModel axes goal.family goal.goal).size
  edges := (fullGridModel axes goal.family goal.goal).edges
  degree := (fullGridModel axes goal.family goal.goal).degree
  agents := (fullGridModel axes goal.family goal.goal).agents
  colours := (fullGridModel axes goal.family goal.goal).colours
  bits := (fullGridModel axes goal.family goal.goal).bits
  time := (fullGridModel axes goal.family goal.goal).time
  admits := (fullGridModel axes goal.family goal.goal).admits

/-- The assembled model carries the assumptions of the variant. -/
theorem assemble_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes goal := rfl

/-- The **solving relation** of the assembled model, unfolded. -/
theorem assemble_solves (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (alg : (assemble axes goal).Algo) (w : (assemble axes goal).World) :
    (assemble axes goal).Solves alg w = fullTask axes goal.family goal.goal alg.1 w := rfl

/-- The **admission** of the assembled model: the instance's placement of the algorithm's team
meets the start policy of the variant. -/
theorem assemble_admits (axes : GraphRobotAxes) (goal : GraphRobotGoal)
    (alg : (assemble axes goal).Algo) (w : (assemble axes goal).World) :
    (assemble axes goal).admits alg w = axes.start.ok (w.start alg.1.team) := rfl

/-- **The visibility axis is not read**: two axes that differ only in the visibility give the
same task. -/
theorem assemble_ignores_visibility (axes : GraphRobotAxes) (v : Visibility)
    (family : GraphRobotFamily) (kind : GoalKind) (alg : GridRobotAlgorithm)
    (w : GridRobotInstance) :
    fullTask { axes with visibility := v } family kind alg w = fullTask axes family kind alg w :=
  rfl

end MobilityMatters.Assemble.ObliviousGridFull

#print axioms MobilityMatters.Assemble.ObliviousGridFull.fullView_colours
#print axioms MobilityMatters.Assemble.ObliviousGridFull.assemble_ignores_visibility
