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
public import MobilityMatters.Assemble.GraphRobots.Core
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.Trace

@[expose] public section

/-!
# The luminous robots on graphs: The axes, the variants, the goals and the assumptions; the record `GraphRobotModel`

Split from `Assemble/GraphRobots.lean` on 12 Nov 2026, verbatim and in the same namespace (the
full names are unchanged); `Assemble/GraphRobots.lean` is the assembler and imports every part.

Since 13 Nov 2026 the values of the axes, their ids, `GraphRobotAxes`, `GraphRobotGoal`,
`axesToAssumptions` and `runExclusive` are in `Assemble/GraphRobots/Core.lean` (moved verbatim,
full names unchanged); this file keeps the old engine's readings of the values (`Scheduler.holdsRun`,
`Visibility.range`, `StartPolicy.ok`, `StartPolicy.pick`, …).  The split of the engine by assumption
gives each value its own file under `Assemble/GraphRobots/Assumptions/`.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Schedule
open AtlasAxis

/-! ## The axes of the model -/

/-- The **round schedule** a scheduler allows.  The asynchronous value requires
the schedule to be **fair** -- every robot is activated in infinitely many rounds
-- which is what rules out the *frozen* execution, in which nobody is ever
activated (`Scheduler.frozen_not_admitted`). -/
def Scheduler.predicate {ι : Type*} : Scheduler → RoundSchedule ι → Prop
  | .fsync => IsFSync
  | .ssync => IsSSync
  | .sequential => IsSequential
  | .async => fun σ => σ.Fair

-- `AsyncRun`, `AsyncRun_iff`, `toAsync_trace` and `AsyncRun.of_fair` are in
-- `Assumptions/Family/Scheduler/Async/Trace.lean` (moved verbatim on 13 Nov 2026).

/-- The **scheduler constraint** on an execution: the round schedule satisfies the
predicate of the axis value, and, for the `async` value, the execution is the
trace of a **fair** asynchronous execution (`AsyncRun`).

The `async` value is the one exception: its semantics is a condition on the
execution and not on the round schedule alone. -/
def Scheduler.holds {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (s : Scheduler) (e : Execution sys alg) : Prop :=
  match s with
  | .fsync => ExecUnder IsFSync e
  | .ssync => ExecUnder IsSSync e
  | .sequential => ExecUnder IsSequential e
  | .async => ExecUnder (fun σ => σ.Fair) e ∧ AsyncRun e

/-- The **scheduler constraint on a run** (S1): the run may be faulty -- the robots
that crash or misbehave do not follow the algorithm -- so the constraint is on the
round schedule, and, for the `async` value, the round schedule is **fair** and a
*fault-free* run is the trace of a fair asynchronous execution (`Async.IsFairTrace`).

A faulty asynchronous run is constrained by the fairness of its round schedule
only: its rounds are atomic, so it is one of the runs of the papers' ASYNC
adversary (an atomic round is an asynchronous step sequence), and the library's
ASYNC stays a **restriction** of the papers' (impossibilities transfer, algorithms
do not; `docs/library-redesign.md` §6, item 6).  On an ordinary execution the
constraint is the one of `Scheduler.holds` (`Scheduler.holdsRun_toRelaxed`). -/
def Scheduler.holdsRun {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (s : Scheduler) (e : RelaxedExecution sys alg) : Prop :=
  match s with
  | .fsync => IsFSync e.sched
  | .ssync => IsSSync e.sched
  | .sequential => IsSequential e.sched
  | .async => e.sched.Fair ∧ (NoFaults e → Async.IsFairTrace alg e.conf)

/-- **On an ordinary execution the run constraint is the execution constraint.** -/
theorem Scheduler.holdsRun_toRelaxed {ι : Type*} [Fintype ι] {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (s : Scheduler) (e : Execution sys alg) :
    s.holdsRun e.toRelaxed ↔ s.holds e := by
  cases s with
  | fsync => exact Iff.rfl
  | ssync => exact Iff.rfl
  | sequential => exact Iff.rfl
  | async =>
    exact ⟨fun h => ⟨h.1, h.2 e.noFaults⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- The **frozen execution**: nobody is ever activated, so the configuration
never changes.  It is the execution the adversary chooses when the model leaves
the round schedule unconstrained. -/
def frozenExecution {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) : Execution sys alg where
  conf := fun _ => c₀
  sched := fun _ => ∅
  adv := adv
  step_eq := by
    intro t
    funext i
    simp [step_of_no_active]

/-- **The frozen execution is not admitted by the asynchronous semantics**: the
empty schedule is not fair -- no robot is ever activated -- so the frozen
execution is not the trace of a fair asynchronous execution.

What it rules out: that the `async` value of the scheduler axis admits the
*frozen* execution, in which the configuration never changes.  Such an execution
is admitted by the round-based executions with an unconstrained schedule, and it
is what makes a claim of the form "the robots deploy themselves" vacuous: a
program that starts already deployed and never moves would satisfy it. -/
theorem Scheduler.frozen_not_admitted {ι : Type*} [Fintype ι] [Nonempty ι] {sys : System ι}
    {S : Type*} (alg : Algorithm sys S) (c₀ : Configuration sys S) (adv : ℕ → sys.Adv) :
    ¬ Scheduler.holds .async (frozenExecution (alg := alg) c₀ adv) := by
  intro h
  have hfair : (frozenExecution (alg := alg) c₀ adv).sched.Fair := h.1
  obtain ⟨t', ht', hmem⟩ := hfair (Classical.choice (inferInstance : Nonempty ι)) 0
  simp [frozenExecution] at hmem

/-- The **range** of the φ-hop view under each value of the visibility axis. -/
def Visibility.range : Visibility → ℕ
  | .phi1 => 1
  | .phi2 => 2
  | .phi3 => 3

/-- The values of the visibility axis are ordered by the range they give: a
robot that sees further sees everything a nearer-sighted robot sees
([Das2016Lights], §1). -/
theorem Visibility.range_mono {a b : Visibility} (h : AssumesLess a b) :
    a.range ≤ b.range := by
  cases a <;> cases b <;> simp [AssumesLess, AtlasAxis.level, Visibility.range] at h ⊢

/-! ### The start policy (S5) -/

/-- The **constraint** a start policy puts on the adversary's placement: none for a
designated start (the placement of the instance is not used) and for an arbitrary
one, and the absence of towers for a tower-free one. -/
def StartPolicy.ok {k : ℕ} {V : Type*} : StartPolicy → (Fin k → V) → Prop
  | .designated, _ => True
  | .towerFree, pos => Function.Injective pos
  | .arbitrary, _ => True

/-- The **placement** the execution starts from: the program's, when the start is
designated, and the adversary's (the instance's) otherwise. -/
def StartPolicy.pick {k : ℕ} {V : Type*} (s : StartPolicy) (program adversary : Fin k → V) :
    Fin k → V :=
  match s with
  | .designated => program
  | .towerFree => adversary
  | .arbitrary => adversary

/-- **Only a designated start is the program's**: under the two other policies the
execution starts from the adversary's placement. -/
theorem StartPolicy.pick_of_ne_designated {k : ℕ} {V : Type*} {s : StartPolicy}
    (h : s ≠ .designated) (program adversary : Fin k → V) :
    s.pick program adversary = adversary := by
  cases s
  · exact absurd rfl h
  · rfl
  · rfl

/-! ## The record of a model -/

/-- The **model** of a variant, before it is put in the framework's `Model`. -/
structure GraphRobotModel where
  /-- an instance of the family -/
  World : Type
  /-- an algorithm for the family -/
  Algo : Type
  /-- the goal the algorithm must meet in the instance -/
  goal : Algo → World → Prop
  /-- the algorithm meets the goal in the instance -/
  Solves : Algo → World → Prop
  /-- the number of robots of the instance -/
  team : World → ℕ
  /-- the number of nodes of the instance -/
  size : World → ℕ
  /-- the number of edges of the instance -/
  edges : World → ℕ
  /-- the maximum degree of the instance -/
  degree : World → ℕ
  /-- the number of robots the algorithm uses -/
  agents : Algo → ℕ
  /-- the number of colours the algorithm uses -/
  colours : Algo → ℕ
  /-- the memory the algorithm uses -/
  bits : Algo → World → ℕ
  /-- the time the algorithm takes -/
  time : Algo → World → ℕ
  /-- the instances the algorithm is admitted on: those whose adversarial start
  satisfies the variant's start policy (S5) -/
  admits : Algo → World → Prop

end MobilityMatters.Assemble.GraphRobots
