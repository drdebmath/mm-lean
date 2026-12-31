module

public import MobilityMatters.Survey.ObliviousExploration.SourceOperational
public import MobilityMatters.Survey.ObliviousExploration.RingEvenTeams
public import MobilityMatters.Survey.ObliviousExploration.PeriodicBridge

@[expose] public section

/-!
# Round-boundary safety for native ring runs

This is a postcondition on the native relaxed trace, not an environment filter.
It records node exclusivity and excludes a simultaneous exchange of endpoints;
a robot may enter a node another robot leaves. It does not model continuous
ASYNC edge occupancy, establish a solver, or certify a source result.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingSafetyAdapter

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-- A single pair of ring boundaries. This alone asserts no movement legality. -/
def BoundarySafe {n k : ℕ} (before after : Fin k → ZMod n) : Prop :=
  Function.Injective before ∧ Function.Injective after ∧
    ∀ i j, i ≠ j → ¬ (after i = before j ∧ after j = before i)

/-- Safety on every boundary of a native ring run, including relaxed runs. -/
def RingSafety {n k : ℕ} {S : Type*} {d : Multiplicity}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : RelaxedExecution (obliviousRingSystem n k d) alg) : Prop :=
  ∀ t, BoundarySafe (fun i => (e.conf t i).1.1)
    (fun i => (e.conf (t + 1) i).1.1)

/-- For a genuine execution, the native postcondition is equivalent to the
formal source round-boundary postcondition for every multiplicity mode. This
alone does not establish equivalence of views or source executions. -/
theorem ringSafety_toRelaxed_iff {n k : ℕ} {S : Type*} {d : Multiplicity}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : Execution (obliviousRingSystem n k d) alg) :
    RingSafety e.toRelaxed ↔ SourceOperational.Safety e.conf := by
  constructor
  · intro h
    constructor
    · intro t
      exact (h t).1
    · intro t i j hij
      exact (h t).2.2 i j hij
  · intro h t
    exact ⟨h.1 t, h.1 (t + 1), h.2 t⟩

/-- The strong-multiplicity source contract has the same trace safety. -/
theorem ringSafety_iff_sourceExclusive {n k : ℕ} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k .strong) S}
    (e : Execution (obliviousRingSystem n k .strong) alg) :
    RingSafety e.toRelaxed ↔ ExclusiveContracts.SourceExclusive e := by
  exact (ringSafety_toRelaxed_iff e).trans (SourceOperational.roundSafety_iff_sourceExclusive e)

/-- The repaired goal reads safety from the relaxed trace itself. -/
def RepairedGoal {n k : ℕ} {S : Type*} {d : Multiplicity}
    (kind : SourceOperational.SourceGoal)
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (e : RelaxedExecution (obliviousRingSystem n k d) alg) : Prop :=
  match kind with
  | .terminating => TerminatingGoal e.conf
  | .exclusivePerpetual => ExclusivePerpetualGoal e.conf (RingSafety e)

/-- All initialized, no-fault runs with the specified schedule are considered;
    safety is not an admissibility condition. -/
def RepairedAlgorithmRoundTask {n k : ℕ} {S : Type*} {d : Multiplicity}
    (scheduler : MobilityMatters.Schedule.RoundSchedule (Fin k) → Prop)
    (kind : SourceOperational.SourceGoal)
    (alg : Algorithm (obliviousRingSystem n k d) S) : Prop :=
  ∀ pos : Fin k → ZMod n, Function.Injective pos →
    ∀ e : RelaxedExecution (obliviousRingSystem n k d) alg,
      e.conf 0 = initialConfiguration (obliviousRingSystem n k d) alg pos →
      NoFaults e → scheduler e.sched → RepairedGoal kind e

/-- Program-level repaired task; choose `IsSSync` for fair SSYNC. -/
def RepairedRoundTask (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (d : Multiplicity)
    (scheduler : MobilityMatters.Schedule.RoundSchedule (Fin p.robots) → Prop)
    (kind : SourceOperational.SourceGoal) : Prop :=
  RepairedAlgorithmRoundTask scheduler kind (p.toAlgorithm w.n d)

/-- Conversion preserves both goal branches, including safety as a goal. -/
theorem repairedGoal_iff_source {n k : ℕ} {S : Type*} {d : Multiplicity}
    {alg : Algorithm (obliviousRingSystem n k d) S}
    (kind : SourceOperational.SourceGoal)
    (e : Execution (obliviousRingSystem n k d) alg) :
    RepairedGoal kind e.toRelaxed ↔ SourceOperational.RoundGoal kind e := by
  cases kind with
  | terminating => rfl
  | exclusivePerpetual =>
    exact and_congr Iff.rfl (ringSafety_toRelaxed_iff e)

/-- The two interfaces quantify over exactly the same no-fault executions.
This does not prove either task nonvacuous or independently establish source-model
fidelity. For terminating exploration, the generic goal requires stabilization
of the entire configuration, including private state. -/
theorem repairedAlgorithmRoundTask_iff_source {n k : ℕ} {S : Type*}
    {d : Multiplicity} (scheduler : MobilityMatters.Schedule.RoundSchedule (Fin k) → Prop)
    (kind : SourceOperational.SourceGoal)
    (alg : Algorithm (obliviousRingSystem n k d) S) :
    RepairedAlgorithmRoundTask scheduler kind alg ↔
      SourceOperational.AlgorithmRoundTask scheduler kind alg := by
  constructor
  · intro h pos hp e hi hs
    exact (repairedGoal_iff_source kind e).mp (h pos hp e.toRelaxed hi e.noFaults hs)
  · intro h pos hp e hi hn hs
    let ex := e.toExecution hn
    exact (repairedGoal_iff_source kind ex).mpr (h pos hp ex hi hs)

/-- In particular, for fair SSYNC and tower-free starts, the repaired task
is equivalent in both directions to the existing source round task. -/
theorem repairedRoundTask_ssync_iff_source (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) (d : Multiplicity) (kind : SourceOperational.SourceGoal) :
    RepairedRoundTask p w d MobilityMatters.Schedule.IsSSync kind ↔
      SourceOperational.SourceRoundTask p w d MobilityMatters.Schedule.IsSSync kind :=
  repairedAlgorithmRoundTask_iff_source _ _ _

/-- Compatibility in the safe direction only: the repaired fair SSYNC task
implies the legacy assembled task for the same program, instance, multiplicity
and goal. The legacy environment can filter unsafe executions and its exclusive
safety condition is weaker; no converse or source-model fidelity is asserted. -/
theorem repairedRoundTask_implies_legacy_ssync
    {P : Assumptions.Model.Topology.RingWholeView.Parts} {d : Multiplicity}
    {kind : SourceOperational.SourceGoal} {p : ObliviousRingProgram}
    {w : ObliviousRingInstance}
    (hstart : P.start = Assumptions.Engine.Start.TowerFree.meaning)
    (hfault : P.faults = Assumptions.Model.Faults.None.meaning)
    (hscheduler : P.scheduler = Assumptions.Family.Scheduler.SSync.meaning)
    (hmult : P.multiplicity = ⟨multiplicityReading d⟩) (hgoal : P.goal = kind.meaning)
    (h : RepairedRoundTask p w d MobilityMatters.Schedule.IsSSync kind) :
    Assumptions.Model.Topology.RingWholeView.task P p w :=
  SourceOperational.sourceRoundTask_implies_legacy_ssync hstart hfault hscheduler hmult hgoal
    ((repairedRoundTask_ssync_iff_source p w d kind).mp h)

/-- Contrapositive of the compatibility implication, not the reverse
implication: failure of the legacy task implies failure of the repaired task. -/
theorem not_repairedRoundTask_of_not_legacy_ssync
    {P : Assumptions.Model.Topology.RingWholeView.Parts} {d : Multiplicity}
    {kind : SourceOperational.SourceGoal} {p : ObliviousRingProgram}
    {w : ObliviousRingInstance}
    (hstart : P.start = Assumptions.Engine.Start.TowerFree.meaning)
    (hfault : P.faults = Assumptions.Model.Faults.None.meaning)
    (hscheduler : P.scheduler = Assumptions.Family.Scheduler.SSync.meaning)
    (hmult : P.multiplicity = ⟨multiplicityReading d⟩) (hgoal : P.goal = kind.meaning)
    (h : ¬ Assumptions.Model.Topology.RingWholeView.task P p w) :
    ¬ RepairedRoundTask p w d MobilityMatters.Schedule.IsSSync kind := by
  intro hr
  exact h (repairedRoundTask_implies_legacy_ssync hstart hfault hscheduler hmult hgoal hr)

/-- Export of the existing fixed-even-team source obstruction, not a new
independent lower bound. It concerns strong multiplicity, exclusive perpetual
exploration and arbitrary common private memory, on this fixed ring. -/
theorem repaired_even_team_impossible_ssync {n k : ℕ} {S : Type*}
    (hn : 3 ≤ n) (hk : 0 < k) (heven : Even k) (hsize : k < n)
    (alg : Algorithm (obliviousRingSystem n k .strong) S) :
    ¬ RepairedAlgorithmRoundTask MobilityMatters.Schedule.IsSSync
      .exclusivePerpetual alg := by
  intro h
  exact RingEvenTeams.source_even_team_impossible_ssync hn hk heven hsize alg
    ((repairedAlgorithmRoundTask_iff_source _ _ _).mp h)

/-- The underlying source proof supplies an actual initialized, fault-free,
fair SSYNC execution failing the repaired goal. It need not always collide:
the failure can instead be perpetual coverage. -/
theorem repaired_even_counterexecution {n r : ℕ} {S : Type*}
    (hn : 3 ≤ n) (hr : 0 < r) (hsize : r * 2 < n)
    (alg : Algorithm (obliviousRingSystem n (r * 2) .strong) S) :
    ∃ start : Fin (r * 2) → ZMod n, Function.Injective start ∧
      ∃ e : RelaxedExecution (obliviousRingSystem n (r * 2) .strong) alg,
        e.conf 0 = initialConfiguration (obliviousRingSystem n (r * 2) .strong) alg start ∧
        NoFaults e ∧ MobilityMatters.Schedule.IsSSync e.sched ∧
        ¬ RepairedGoal .exclusivePerpetual e := by
  obtain ⟨start, hp, e, hi, hfs, _hfair, hf⟩ :=
    RingEvenTeams.source_even_team_counterexample hn hr hsize alg
  let : Nonempty (Fin (r * 2)) := ⟨⟨0, by omega⟩⟩
  refine ⟨start, hp, e.toRelaxed, hi, e.noFaults, hfs.isSSync, ?_⟩
  intro hg
  exact hf ((repairedGoal_iff_source .exclusivePerpetual e).mp hg)

/-- Export of the existing fixed-parameter periodic source obstruction. The
initialized, fault-free counterexecution is safe on every round boundary and
is fair FSYNC (hence fair SSYNC); it fails per-robot perpetual coverage. This
is not a separate impossibility result or an event-level ASYNC claim. -/
theorem repaired_periodic_counterexecution {n k : ℕ} {S : Type}
    (h : ExclusiveContracts.PeriodicParameters n k)
    (alg : Algorithm (obliviousRingSystem n k .strong) S) :
    ∃ start : Fin k → ZMod n, Function.Injective start ∧
      ∃ e : RelaxedExecution (obliviousRingSystem n k .strong) alg,
        e.conf 0 = initialConfiguration (obliviousRingSystem n k .strong) alg start ∧
        NoFaults e ∧ MobilityMatters.Schedule.IsFSync e.sched ∧
        MobilityMatters.Schedule.IsSSync e.sched ∧ RingSafety e ∧
        ¬ RepairedGoal .exclusivePerpetual e := by
  obtain ⟨start, hp, e, hi, hfs, hsafe, hfail⟩ :=
    PeriodicBridge.source_periodic_exclusive_obstruction n k h S alg
  let : Nonempty (Fin k) := ⟨⟨0, h.positive⟩⟩
  refine ⟨start, hp, e.toRelaxed, hi, e.noFaults, hfs, hfs.isSSync,
    (ringSafety_iff_sourceExclusive e).mpr hsafe, ?_⟩
  intro hg
  exact hfail ((repairedGoal_iff_source .exclusivePerpetual e).mp hg)

/-- Fixed-parameter fair SSYNC impossibility, exported from the same periodic
source proof for strong multiplicity and arbitrary common private memory. -/
theorem repaired_periodic_impossible_ssync {n k : ℕ} {S : Type}
    (h : ExclusiveContracts.PeriodicParameters n k)
    (alg : Algorithm (obliviousRingSystem n k .strong) S) :
    ¬ RepairedAlgorithmRoundTask MobilityMatters.Schedule.IsSSync
      .exclusivePerpetual alg := by
  obtain ⟨start, hp, e, hi, hn, _, hs, _, hf⟩ :=
    repaired_periodic_counterexecution h alg
  intro ht
  exact hf (ht start hp e hi hn hs)

/-- Two robots on a four-node ring: 0→1, 1→2 is a safe handoff;
0→1, 1→0 is an exchange and is unsafe. These are boundary checks, not
assertions that a particular algorithm generates either transition. -/
example :
    BoundarySafe (fun i : Fin 2 => if i = 0 then (0 : ZMod 4) else 1)
      (fun i => if i = 0 then (1 : ZMod 4) else 2) ∧
    ¬ BoundarySafe (fun i : Fin 2 => if i = 0 then (0 : ZMod 4) else 1)
      (fun i => if i = 0 then (1 : ZMod 4) else 0) := by
  unfold BoundarySafe Function.Injective
  decide

end MobilityMatters.Survey.ObliviousExploration.RingSafetyAdapter
