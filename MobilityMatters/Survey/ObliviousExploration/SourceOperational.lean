module

public import MobilityMatters.Survey.ObliviousExploration.ExclusiveContracts
public import MobilityMatters.Common.Async
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.SSync
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Terminating
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.ExclusivePerpetual

@[expose] public section

/-!
# Source operational tasks for oblivious ring exploration

The round task quantifies over actual initialized executions from every
tower-free start. Node collisions and opposite-edge exchanges are failures of
the exclusive goal, never assumptions on an admissible execution. Multiplicity
is an explicit parameter, and fault freedom is enforced by `Common.Execution`.

The asynchronous task quantifies directly over `Async.AsyncExecution`, including
stale snapshots and held actions. Its event discipline starts each robot with
Look, follows Look--Compute--Move, and keeps a robot's Look frame through its
Move. The latter condition is needed because the generic asynchronous engine
passes the event's adversary parameter to `System.move`.

Sources: Blin2010Exclusive, report Section 2 (PDF p. 3), and
Flocchini2013Ring, Section 2.1 (printed pp. 5--7). Both use instantaneous graph
moves with independently interleaved phases. These are source-task interfaces,
not a completed assembler migration or proof of a positive algorithm. The
serial-event asynchronous interface does not yet certify coverage of arbitrary
simultaneous move batches; no such coverage theorem is assumed or claimed.
-/

namespace MobilityMatters.Survey.ObliviousExploration.SourceOperational

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-- The two exploration tasks require different algorithms. -/
inductive SourceGoal where
  | terminating
  | exclusivePerpetual

def SourceGoal.toGoalKind : SourceGoal → GoalKind
  | .terminating => .terminating
  | .exclusivePerpetual => .exclusivePerpetual

/-- Exact node and opposite-edge safety, read as a postcondition on a trace. -/
def Safety {n k : ℕ} {S : Type*} {d : Multiplicity}
    (c : ℕ → Configuration (obliviousRingSystem n k d) S) : Prop :=
  (∀ t, Function.Injective (fun i => (c t i).1.1)) ∧
    ∀ t i j, i ≠ j →
      ¬ ((c (t+1) i).1.1 = (c t j).1.1 ∧ (c (t+1) j).1.1 = (c t i).1.1)

def RoundSafety {n k : ℕ} {S : Type*} {d : Multiplicity}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Execution (obliviousRingSystem n k d) alg) : Prop := Safety e.conf

theorem roundSafety_iff_sourceExclusive {n k : ℕ} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k .strong) S}
    (e : Execution (obliviousRingSystem n k .strong) alg) :
    RoundSafety e ↔ ExclusiveContracts.SourceExclusive e := Iff.rfl

/-- Success includes safety rather than filtering unsafe executions out. -/
def Goal {n k : ℕ} {S : Type*} {d : Multiplicity}
    (kind : SourceGoal) (c : ℕ → Configuration (obliviousRingSystem n k d) S) : Prop :=
  match kind with
  | .terminating => TerminatingGoal c
  | .exclusivePerpetual => ExclusivePerpetualGoal c (Safety c)

def RoundGoal {n k : ℕ} {S : Type*} {d : Multiplicity}
    (kind : SourceGoal) {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Execution (obliviousRingSystem n k d) alg) : Prop := Goal kind e.conf

/-- The generic source round task, allowing arbitrary common private memory in
impossibility statements. Initialization is the algorithm's common state. -/
def AlgorithmRoundTask {n k : ℕ} {S : Type*} {d : Multiplicity}
    (scheduler : RoundSchedule (Fin k) → Prop) (kind : SourceGoal)
    (alg : Algorithm (obliviousRingSystem n k d) S) : Prop :=
  ∀ pos : Fin k → ZMod n, Function.Injective pos →
    ∀ e : Execution (obliviousRingSystem n k d) alg,
      e.conf 0 = initialConfiguration (obliviousRingSystem n k d) alg pos →
      scheduler e.sched → RoundGoal kind e

/-- The oblivious source program's round task; the team remains `p.robots`,
and the adversary chooses every tower-free placement on the instance. -/
def SourceRoundTask (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (d : Multiplicity) (scheduler : RoundSchedule (Fin p.robots) → Prop)
    (kind : SourceGoal) : Prop :=
  AlgorithmRoundTask scheduler kind (p.toAlgorithm w.n d)

/-- Restricting the scheduler class preserves correctness. -/
theorem AlgorithmRoundTask.mono_scheduler {n k : ℕ} {S : Type*} {d : Multiplicity}
    {P Q : RoundSchedule (Fin k) → Prop} {kind : SourceGoal}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (h : AlgorithmRoundTask P kind alg) (hPQ : ∀ σ, Q σ → P σ) :
    AlgorithmRoundTask Q kind alg := by
  intro pos hp e hi hs
  exact h pos hp e hi (hPQ e.sched hs)

/-- Fair FSYNC is a subcase of the source SSYNC task for a positive team. -/
theorem AlgorithmRoundTask.fsync_of_ssync {n k : ℕ} {S : Type*} {d : Multiplicity}
    {kind : SourceGoal} {alg : Algorithm (obliviousRingSystem n k d) S}
    (hk : 0 < k) (h : AlgorithmRoundTask IsSSync kind alg) :
    AlgorithmRoundTask IsFSync kind alg := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact h.mono_scheduler (fun _ hfs => hfs.isSSync)

/-- A concrete initialized allowed failing execution refutes the source task.
There is no hypothesis asserting safety of that execution. -/
theorem not_algorithmRoundTask_of_counterexample {n k : ℕ} {S : Type*}
    {d : Multiplicity} {scheduler : RoundSchedule (Fin k) → Prop}
    {kind : SourceGoal} {alg : Algorithm (obliviousRingSystem n k d) S}
    (pos : Fin k → ZMod n) (hp : Function.Injective pos)
    (e : Execution (obliviousRingSystem n k d) alg)
    (hi : e.conf 0 = initialConfiguration (obliviousRingSystem n k d) alg pos)
    (hs : scheduler e.sched) (hf : ¬ RoundGoal kind e) :
    ¬ AlgorithmRoundTask scheduler kind alg := by
  intro h
  exact hf (h pos hp e hi hs)

/-- Any node collision falsifies the source exclusive goal, regardless of
whether all robots otherwise visit every node infinitely often. -/
theorem not_exclusive_goal_of_collision {n k : ℕ} {S : Type*} {d : Multiplicity}
    (c : ℕ → Configuration (obliviousRingSystem n k d) S)
    (t : ℕ) (i j : Fin k) (hij : i ≠ j) (hnode : (c t i).1.1 = (c t j).1.1) :
    ¬ Goal .exclusivePerpetual c := by
  intro hg
  exact hij (hg.2.1 t hnode)

/-- An opposite exchange falsifies the source goal even if the two boundary
configurations are both node-exclusive. -/
theorem not_exclusive_goal_of_edge_exchange {n k : ℕ} {S : Type*} {d : Multiplicity}
    (c : ℕ → Configuration (obliviousRingSystem n k d) S)
    (t : ℕ) (i j : Fin k) (hij : i ≠ j)
    (hi : (c (t+1) i).1.1 = (c t j).1.1)
    (hj : (c (t+1) j).1.1 = (c t i).1.1) : ¬ Goal .exclusivePerpetual c := by
  intro hg
  exact hg.2.2 t i j hij ⟨hi, hj⟩

/-- The **meaning of the goal** of a source goal: the value file of the goal of the family
(`Family/Goal/ObliviousExploration/*`). -/
def SourceGoal.meaning : SourceGoal → Assumptions.Family.Goal.Meaning
  | .terminating => Assumptions.Family.Goal.ObliviousExploration.Terminating.meaning
  | .exclusivePerpetual => Assumptions.Family.Goal.ObliviousExploration.ExclusivePerpetual.meaning

/-- The source SSYNC task implies the legacy fresh-view SSYNC task. This is
the safe direction: legacy filters out some unsafe runs, and asks only node
safety. The converse is deliberately not asserted.

Stated over the meanings of the assumptions (the split of the graph-robot engine by
assumption, 13 Nov 2026): the parts of a ring with the papers' view whose start is tower-free,
faults none, scheduler SSYNC, multiplicity the reading of the value `d`, and goal the source
goal's. -/
theorem sourceRoundTask_implies_legacy_ssync
    {P : Assumptions.Model.Topology.RingWholeView.Parts} {d : Multiplicity}
    {kind : SourceGoal} {p : ObliviousRingProgram} {w : ObliviousRingInstance}
    (hstart : P.start = Assumptions.Engine.Start.TowerFree.meaning)
    (hfault : P.faults = Assumptions.Model.Faults.None.meaning)
    (hscheduler : P.scheduler = Assumptions.Family.Scheduler.SSync.meaning)
    (hmult : P.multiplicity = ⟨multiplicityReading d⟩) (hgoal : P.goal = kind.meaning)
    (h : SourceRoundTask p w d IsSSync kind) :
    Assumptions.Model.Topology.RingWholeView.task P p w := by
  obtain ⟨sch, chi, exc, fau, cr, st, mul, gl⟩ := P
  dsimp only at hstart hfault hscheduler hmult hgoal
  subst hstart hfault hscheduler hmult hgoal
  intro pos hp e hi henv hs
  have hinj : Function.Injective pos := hp
  have hn : NoFaults e := henv.2.2.1
  have hss : IsSSync e.sched := hs
  have hg := h pos hinj (e.toExecution hn) hi hss
  cases kind with
  | terminating => exact hg
  | exclusivePerpetual =>
    refine ⟨hg.1, ?_⟩
    intro t i j hij heq
    exact hij (hg.2.1 t heq)

/-! ## Genuine asynchronous event interface -/

/-- The first event of every robot is Look. `Async.Ordered` alone constrains
only successors and does not impose this initial condition. -/
def StartsWithLook {k : ℕ} (ev : ℕ → Async.Event (Fin k)) : Prop :=
  ∀ t i, Async.isEventOf (ev t) i →
    (∀ s < t, ¬ Async.isEventOf (ev s) i) → ev t = .look i

/-- The last Look strictly before an event. -/
def LastLookBefore {k : ℕ} (ev : ℕ → Async.Event (Fin k)) (t : ℕ)
    (i : Fin k) (l : ℕ) : Prop :=
  l < t ∧ ev l = .look i ∧ ∀ u, l < u → u < t → ev u ≠ .look i

/-- A moving robot uses the frame of its own preceding Look. Frames may
change independently between cycles; no common chirality is imposed. -/
def MoveUsesLookFrame {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg) : Prop :=
  ∀ t i, e.ev t = .move i → ∃ l, LastLookBefore e.ev t i l ∧ e.adv t i = e.adv l i

/-- Allowed genuine asynchronous runs. Safety is absent from this environment:
unsafe source executions remain available as counterexamples. -/
def AllowedAsync {n k : ℕ} {d : Multiplicity} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg) : Prop :=
  e.Ordered ∧ StartsWithLook e.ev ∧ e.Fair ∧ MoveUsesLookFrame e

/-- Full quantification over genuine asynchronous event executions, not an
existential asynchronous expansion of a fresh-view round run. There is no fault
filter: the event engine itself follows the single program. -/
def AlgorithmAsyncTask {n k : ℕ} {S : Type*} {d : Multiplicity}
    (kind : SourceGoal) (alg : Algorithm (obliviousRingSystem n k d) S) : Prop :=
  ∀ pos : Fin k → ZMod n, Function.Injective pos →
    ∀ e : Async.AsyncExecution (obliviousRingSystem n k d) alg,
      e.c₀ = initialConfiguration (obliviousRingSystem n k d) alg pos →
      AllowedAsync e → Goal kind e.conf

def SourceAsyncTask (kind : SourceGoal) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) (d : Multiplicity) : Prop :=
  AlgorithmAsyncTask kind (p.toAlgorithm w.n d)

/-- The frame contract supplies an actual preceding Look for every Move. -/
theorem allowedAsync_move_frame {n k : ℕ} {S : Type*} {d : Multiplicity}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    {e : Async.AsyncExecution (obliviousRingSystem n k d) alg}
    (he : AllowedAsync e) (t : ℕ) (i : Fin k) (hm : e.ev t = .move i) :
    ∃ l, LastLookBefore e.ev t i l ∧ e.adv t i = e.adv l i := he.2.2.2 t i hm

/-- On an actual Move, the event engine applies the held action to the saved
Look configuration in that Look's frame, rather than silently changing its
physical direction. The action/configuration premises expose the engine state,
not assumed correctness of any source algorithm. -/
theorem async_move_in_look_frame {n k : ℕ} {S : Type*} {d : Multiplicity}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Async.AsyncExecution (obliviousRingSystem n k d) alg)
    (t l : ℕ) (i : Fin k) (a : RingStep)
    (cf : Fin k → ZMod n × Unit)
    (hm : e.ev t = .move i) (ha : (e.state t).act i = some a)
    (hc : (e.state t).seen i = some cf) (hf : e.adv t i = e.adv l i) :
    (e.conf (t+1) i).1.1 = (obliviousRingSystem n k d).move (e.adv l) cf i a := by
  classical
  change (((e.state t).run alg (e.adv t) (e.ev t)).conf i).1.1 = _
  rw [hm]
  simp only [Async.AState.run, ha, hc]
  cases a <;> simp [obliviousRingSystem, hf, Function.update]

end MobilityMatters.Survey.ObliviousExploration.SourceOperational
