module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.Base
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Exclusivity
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

@[expose] public section

/-!
# The robots on graphs: the topology `ring` with the papers' whole view

The topology **ring** of the family `oblivious-exploration`, with the **papers' view**: every
robot reads the multiplicities of the whole ring, in an orientation the adversary chooses
([Flocchini2013Ring], §2.1; see `Assemble/GraphRobots/Ring.lean`, S10).  The instances, the programs
and the steps (moved verbatim from `Assemble/GraphRobots/Ring.lean` on 13 Nov 2026, full names
unchanged), and the **assembler of a variant from the meanings of its assumptions**: the system is
built from the multiplicity detection's reading of a node (`Engine/Multiplicity`).

Part of the split of the graph-robot engine by assumption (`ownscratch/assumption-split/design.md`).

The instances, the programs and the system are in `Topology/RingWholeView/Base.lean`.
-/
/-! ## The assembler of a variant on a ring with the papers' view, from the meanings of its assumptions -/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.Assumptions

/-- The **system of the oblivious robots on a ring** of `n` nodes whose view reads a node with
`c` robots as `read c` (the multiplicity detection's reading): the system
`obliviousRingSystem n k d` of the engine, with the reading as a parameter. -/
def system (n k : ℕ) (read : ℕ → ℕ) : System (Fin k) where
  Pos := ZMod n
  Light := Unit
  Snap := RingView n
  Act := RingStep
  Adv := Fin k → Bool
  look := fun adv c i x =>
    read (ringCount (fun j => (c j).1) ((c i).1 + ringSign n (adv i) * x))
  move := fun adv c i a =>
    match a with
    | .stay => (c i).1
    | .forward => (c i).1 + ringSign n (adv i)
    | .backward => (c i).1 - ringSign n (adv i)

/-- The **algorithm** a program gives: no state, no light, the action of the program. -/
def toAlgorithm (p : ObliviousRingProgram) (n : ℕ) (read : ℕ → ℕ) :
    Algorithm (system n p.robots read) Unit where
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), p.compute n v)

/-- A **run** of a program (S1): a relaxed execution. -/
abbrev Run (p : ObliviousRingProgram) (n : ℕ) (read : ℕ → ℕ) : Type :=
  RelaxedExecution (system n p.robots read) (toAlgorithm p n read)

/-- The **meanings** a variant on a ring with the papers' view is assembled from.  The memory and
the visibility are not read: the robots are oblivious and see the whole ring. -/
structure Parts where
  /-- the scheduler (`Family/Scheduler/*`) -/
  scheduler : Family.Scheduler.Meaning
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
  /-- the multiplicity detection (`Engine/Multiplicity/*`) -/
  multiplicity : Engine.Multiplicity.Meaning
  /-- the goal (`Family/Goal/<Family>/*`) -/
  goal : Family.Goal.Meaning

/-- The **environment** of a run: with a common chirality every orientation is `+1`; the
exclusivity's clause; the four clauses of the faults. -/
def env (P : Parts) {p : ObliviousRingProgram} {n : ℕ} {read : ℕ → ℕ} (e : Run p n read) : Prop :=
  (P.chirality.common → ∀ t i, e.adv t i = true) ∧
    P.exclusivity.clause e ∧ P.faults.noFaults e ∧ P.faults.crash P.crashes e ∧
    P.faults.weak P.crashes e ∧ P.faults.strong P.crashes e

/-- The **task**: from every start the start policy allows, every run the environment and the
scheduler allow meets the goal. -/
def task (P : Parts) (p : ObliviousRingProgram) (w : ObliviousRingInstance) : Prop :=
  ∀ pos : Fin p.robots → ZMod w.n, P.start.allows (p.initPos w.n w.hn) pos →
    ∀ e : Run p w.n P.multiplicity.reading,
      e.conf 0 = initialConfiguration (system w.n p.robots P.multiplicity.reading)
        (toAlgorithm p w.n P.multiplicity.reading) pos →
      env P e → P.scheduler.run e → P.goal.run P.crashes e

/-- **The model of a variant on a ring with the papers' view**, composed from the meanings of its
assumptions; admitted on the rings with more nodes than robots (S10). -/
noncomputable def assemble (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) : Model where
  assumptions := axesToAssumptions axes goal
  World := ObliviousRingInstance
  Algo := ObliviousRingProgram
  goal p w := task P p w
  Solves p w := task P p w
  team _ := 0
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents p := p.robots
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0
  admits p w := 0 < p.robots ∧ p.robots < w.n

/-- The composed model carries the assumptions of the variant. -/
theorem assemble_assumptions (axes : GraphRobotAxes) (goal : GraphRobotGoal) (P : Parts) :
    (assemble axes goal P).assumptions = axesToAssumptions axes goal := rfl

end MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView
