module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView.Base
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

@[expose] public section

/-!
# The robots on graphs: the topology `grid` with the papers' whole view

The topology **grid** of the family `oblivious-exploration` (`topology = grid`), with the view of
[Devismes2012Grid]: every robot sees the whole grid (the φ-hop view with the range `a + b`,
`Topology/GridWholeView/Base.lean`), written in a frame the adversary chooses among the symmetries
of the grid.  The instances, the programs and the system are the grid's (`Topology/Grid/Base.lean`).
This file is the **assembler of a variant from the meanings of its assumptions** (stage 3 of the
split of the graph-robot engine by assumption, 13 Nov 2026, `ownscratch/assumption-split-3/`).

The visibility axis is not read (the view is the whole grid, as in the old
`Assemble/ObliviousGridFull.lean`, whose `assemble_ignores_visibility` says so), so `Parts` has no
visibility slot, as `Topology/RingWholeView.lean`.  The multiplicity detection is the strong one of
the φ-hop view (the survey's default for the family).

`Assemble/GraphRobots/SplitCheck.lean` proves that this assembler, at the parts the old engine reads
off the axes, is `Assemble.ObliviousGridFull.assemble` (`assemble_eq_gridWholeView`).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.Assumptions
open MobilityMatters.Assemble.ObliviousGridFull

/-- The **meanings** a variant on the grid with the whole view is assembled from. -/
structure Parts where
  /-- the scheduler (`Family/Scheduler/*`) -/
  scheduler : Family.Scheduler.Meaning
  /-- the memory (`Family/Memory/*`) -/
  memory : Family.Memory.Meaning
  /-- the chirality (`Family/Chirality/*`) -/
  chirality : Family.Chirality.Meaning
  /-- the exclusivity (`Engine/Exclusivity/*`) -/
  exclusivity : Engine.Exclusivity.Meaning
  /-- the faults (`Model/Faults/*`) -/
  faults : Model.Faults.Meaning
  /-- the crash budget `f` of the variant -/
  crashes : ℕ
  /-- the start policy (`Engine/Start/*`) -/
  start : Engine.Start.Meaning
  /-- the goal (`Family/Goal/<Family>/*`) -/
  goal : Family.Goal.Meaning

/-- The **environment** of a run on a grid: with a common chirality only the rotations of the grid
(`Graphs.GridChirality.Allowed`); the exclusivity's clause; the four clauses of the faults. -/
def env (P : Parts) {c K : ℕ} {p : GridRobotProgram c K} {a b : ℕ} {ha : 1 ≤ a} {hb : 1 ≤ b}
    {φ : ℕ} (e : GridRobotProgram.Run p a b ha hb φ) : Prop :=
  (∀ t i, P.chirality.common → e.adv t i ∈ Graphs.GridChirality.Allowed a b .common) ∧
    P.exclusivity.clause e ∧ P.faults.noFaults e ∧ P.faults.crash P.crashes e ∧
    P.faults.weak P.crashes e ∧ P.faults.strong P.crashes e

/-- The **task** of a variant on a grid with the whole view: every run from the start of the
start policy, with the view of range `a + b`, that the environment and the scheduler allow meets
the goal. -/
def task (P : Parts) (alg : GridRobotAlgorithm) (w : GridRobotInstance) : Prop :=
  ∀ e : GridRobotProgram.Run alg.program w.a w.b w.ha w.hb (fullRange w.a w.b),
    e.conf 0 = initialConfiguration
        (gridSystem w.a w.b (fullRange w.a w.b) (Fin alg.colours) alg.program.robots)
        (alg.program.toAlgorithm w.a w.b (fullRange w.a w.b))
        (P.start.pick (alg.program.initPos w.a w.b w.ha w.hb) (w.start alg.program.robots)) →
    env P e → P.scheduler.run e → P.goal.run P.crashes e

/-- **The model of a variant on a grid with the whole view**, composed from the meanings of its
assumptions; the measures are the ones of the old engine's grid model. -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) : Model where
  assumptions := axesToAssumptions axes goal
  World := GridRobotInstance
  Algo := { alg : GridRobotAlgorithm // P.memory.admissible alg.colours alg.states }
  goal alg w := task P alg.1 w
  Solves alg w := task P alg.1 w
  team _ := 0
  size w := w.a * w.b
  edges w := w.a * (w.b - 1) + w.b * (w.a - 1)
  degree w := if w.a ≤ 2 ∧ w.b ≤ 2 then 2 else if w.a ≤ 2 ∨ w.b ≤ 2 then 3 else 4
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := P.start.ok (w.start alg.1.team)

/-- The composed model carries the assumptions of the variant. -/
theorem assemble_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) :
    (assemble axes goal P).assumptions = axesToAssumptions axes goal := rfl

/-- The **solving relation** of the composed model, unfolded. -/
theorem assemble_solves (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts)
    (alg : (assemble axes goal P).Algo) (w : (assemble axes goal P).World) :
    (assemble axes goal P).Solves alg w = task P alg.1 w := rfl

/-- The **admission** of the composed model: the instance's placement of the algorithm's team
meets the start policy. -/
theorem assemble_admits (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts)
    (alg : (assemble axes goal P).Algo) (w : (assemble axes goal P).World) :
    (assemble axes goal P).admits alg w = P.start.ok (w.start alg.1.team) := rfl

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridWholeView
