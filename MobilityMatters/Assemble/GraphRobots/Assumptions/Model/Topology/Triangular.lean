module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Triangular.Base
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

@[expose] public section

/-!
# The robots on graphs: the topology `triangular`

The topology **triangular** of the family `exploration-luminous` (`network = triangular`): the
rectangle enclosed triangular grid of [Das2025Triangular] with the egocentric φ-hop view of
`Graphs/TriangularGrid.lean`.  The instances, the programs and the system (moved verbatim from
`Assemble/GraphRobots/Triangular.lean` on 13 Nov 2026, full names unchanged), and the **assembler of
a variant on the triangular grid from the meanings of its assumptions**.

Part of the split of the graph-robot engine by assumption (`ownscratch/assumption-split/design.md`).

The instances, the programs and the system are in `Topology/Triangular/Base.lean`.
-/
/-! ## The assembler of a variant on the triangular grid, from the meanings of its assumptions -/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Triangular

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.Assumptions

/-- The **meanings** a variant on the triangular grid is assembled from. -/
structure Parts where
  /-- the scheduler (`Family/Scheduler/*`) -/
  scheduler : Family.Scheduler.Meaning
  /-- the memory (`Family/Memory/*`) -/
  memory : Family.Memory.Meaning
  /-- the visibility (`Family/Visibility/*`) -/
  visibility : Family.Visibility.Meaning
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
  /-- the frame consistency (`Engine/FrameConsistency/*`) -/
  frameConsistency : Engine.FrameConsistency.Meaning
  /-- the goal (`Family/Goal/<Family>/*`) -/
  goal : Family.Goal.Meaning

/-- The **start configuration** of a program on a triangular grid instance under the meaning of
a start policy: the configuration every run of the task starts from.  It restates the old engine's
`TriRobotProgram.startConfig` (a function of the start policy's value) over the meaning of the
axis (`Engine/Start`). -/
noncomputable def startConfig {c K : ℕ} (S : Engine.Start.Meaning) (p : TriRobotProgram c K)
    (w : TriRobotInstance) (φ : ℕ) :
    Configuration (triSystem w.a w.b φ (Fin c) p.robots) (Fin K) :=
  initialConfiguration (triSystem w.a w.b φ (Fin c) p.robots) (p.toAlgorithm w.a w.b φ)
    (S.pick (p.initPos w.a w.b w.ha w.hb) (w.start p.robots))

/-- The **environment** of a run on the triangular grid: with a common chirality only the six
rotations of the hexagon (`Graphs.TriFrame.Oriented`); the exclusivity's clause; the four clauses
of the faults; with frame consistency per robot, each robot keeps the mirror bit of its first
frame. -/
def env (P : Parts) {c K : ℕ} {p : TriRobotProgram c K} {a b : ℕ} {ha : 3 ≤ a} {hb : 3 ≤ b}
    {φ : ℕ} (e : TriRobotProgram.Run p a b ha hb φ) : Prop :=
  (∀ t i, P.chirality.common → Graphs.TriFrame.Oriented (e.adv t i)) ∧
    P.exclusivity.clause e ∧ P.faults.noFaults e ∧ P.faults.crash P.crashes e ∧
    P.faults.weak P.crashes e ∧ P.faults.strong P.crashes e ∧
    (P.frameConsistency.perRobot → ∀ t i, (e.adv t i).mirror = (e.adv 0 i).mirror)

/-- The **task** of a variant on the triangular grid. -/
def task (P : Parts) (alg : TriRobotAlgorithm) (w : TriRobotInstance) : Prop :=
  ∀ e : TriRobotProgram.Run alg.program w.a w.b w.ha w.hb P.visibility.range,
    e.conf 0 = initialConfiguration
        (triSystem w.a w.b P.visibility.range (Fin alg.colours) alg.program.robots)
        (alg.program.toAlgorithm w.a w.b P.visibility.range)
        (P.start.pick (alg.program.initPos w.a w.b w.ha w.hb) (w.start alg.program.robots)) →
    env P e → P.scheduler.run e → P.goal.run P.crashes e

/-- **The model of a variant on the triangular grid**, composed from the meanings of its
assumptions; the measures are the ones of the engine's triangular model. -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) : Model where
  assumptions := axesToAssumptions axes goal
  World := TriRobotInstance
  Algo := { alg : TriRobotAlgorithm // P.memory.admissible alg.colours alg.states }
  goal alg w := task P alg.1 w
  Solves alg w := task P alg.1 w
  team _ := 0
  size w := w.a * w.b
  edges w := w.a * (w.b - 1) + (w.a - 1) * (2 * w.b - 1)
  degree _ := 6
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := P.start.ok (w.start alg.1.team)

/-- The composed model carries the assumptions of the variant. -/
theorem assemble_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) :
    (assemble axes goal P).assumptions = axesToAssumptions axes goal := rfl

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Triangular
