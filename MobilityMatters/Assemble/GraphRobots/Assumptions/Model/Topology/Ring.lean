module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring.Base
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

@[expose] public section

/-!
# The robots on graphs: the topology `ring` (φ-hop view)

The topology **ring** of the families `exploration-luminous` (`network = ring`) and of the model
*mobile agents on graphs* (`topology = ring`), with the φ-hop view of `Graphs/Robots.lean`: the
instances, the programs and the system of the robots on a ring (moved verbatim from
`Assemble/GraphRobots/Ring.lean` on 13 Nov 2026, full names unchanged), and the **assembler of a
variant on a ring from the meanings of its assumptions** (`Parts`, `env`, `task`, `assemble`): no
value of any axis is matched on; the axes record only names the variant (`axesToAssumptions`).

Part of the split of the graph-robot engine by assumption (`ownscratch/assumption-split/design.md`).

The instances, the programs and the system are in `Topology/Ring/Base.lean`.
-/
/-! ## The assembler of a variant on a ring, from the meanings of its assumptions -/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.Assumptions

/-- The **meanings** a variant on a ring is assembled from: one per assumption the engine reads
on a ring, each taken from that assumption's own file, and the crash budget of the variant. -/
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
  /-- the goal (`Family/Goal/<Family>/*`) -/
  goal : Family.Goal.Meaning

/-- The **environment** of a run on a ring: with a common chirality the adversary gives only the
frames of `Graphs.RingChirality.Allowed n hn .common` (the ring's oriented frames); the
exclusivity's clause; the four clauses of the faults, for the crash budget. -/
def env (P : Parts) {c K : ℕ} {p : GraphRobotProgram c K} {n : ℕ} {hn : 2 ≤ n} {φ : ℕ}
    (e : GraphRobotProgram.Run p n hn φ) : Prop :=
  (∀ t i, P.chirality.common → e.adv t i ∈ Graphs.RingChirality.Allowed n hn .common) ∧
    P.exclusivity.clause e ∧ P.faults.noFaults e ∧ P.faults.crash P.crashes e ∧
    P.faults.weak P.crashes e ∧ P.faults.strong P.crashes e

/-- The **task** of a variant on a ring: the program runs with its own team, with the view of the
visibility's range, from the placement of the start policy, and every run the environment and the
scheduler allow meets the goal. -/
def task (P : Parts) (alg : GraphRobotAlgorithm) (w : GraphRobotInstance) : Prop :=
  ∀ e : GraphRobotProgram.Run alg.program w.n w.hn P.visibility.range,
    e.conf 0 = initialConfiguration
        (graphSystem w.n w.hn P.visibility.range (Fin alg.colours) alg.program.robots)
        (alg.program.toAlgorithm w.n w.hn P.visibility.range)
        (P.start.pick (alg.program.initPos w.n w.hn) (w.start alg.program.robots)) →
    env P e → P.scheduler.run e → P.goal.run P.crashes e

/-- **The model of a variant on a ring**, composed from the meanings of its assumptions.  The axes
and the goal record only *name* the variant: they give the list of its assumptions, the one the
generated claims compare against; every meaning comes from `P`.  The measures are the ones of the
ring model of the engine (the team is a measure of the algorithm, `team = 0`). -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) : Model where
  assumptions := axesToAssumptions axes goal
  World := GraphRobotInstance
  Algo := { alg : GraphRobotAlgorithm // P.memory.admissible alg.colours alg.states }
  goal alg w := task P alg.1 w
  Solves alg w := task P alg.1 w
  team _ := 0
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents alg := alg.1.team
  colours alg := alg.1.colours
  bits alg _ := bits (S := Fin alg.1.states)
  time _ _ := 0
  admits alg w := P.start.ok (w.start alg.1.team)

/-- The composed model carries the assumptions of the variant. -/
theorem assemble_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) :
    (assemble axes goal P).assumptions = axesToAssumptions axes goal := rfl

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring
