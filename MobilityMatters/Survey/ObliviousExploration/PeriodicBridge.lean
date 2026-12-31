module

public import MobilityMatters.Survey.ObliviousExploration.PeriodicGeometry
public import MobilityMatters.Survey.ObliviousExploration.PeriodicControl
public import MobilityMatters.Survey.ObliviousExploration.PeriodicSafety
public import MobilityMatters.Survey.ObliviousExploration.ExclusiveContracts
public import MobilityMatters.Survey.ObliviousExploration.Models.RingExclusivePerpetual
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingExclusivePerpetual

@[expose] public section

/-!
# Native periodic exclusive-exploration obstruction

This module connects actual native count views, arbitrary private memory, uniform
initialization, a fair FSYNC execution, node/edge safety and failure of per-robot
coverage. The final fixed-parameter statement has no uniform-view or correctness
premise: the view equality is proved from the native count implementation.
Compiler and axiom audit evidence is recorded in the accompanying verification batch.
Broader source claims require their own contracts and proofs.
-/

namespace MobilityMatters.Survey.ObliviousExploration.PeriodicBridge
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration
open PeriodicGeometry PeriodicControl ExclusiveContracts

/-- The native synchronous counterexecution, including the memory recurrence. -/
def execution {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) :
    Execution (obliviousRingSystem (k*m) k .strong) alg where
  conf := counterConfiguration alg (view k m) (positions k m)
  sched := fun _ => Set.univ
  adv := frames alg (view k m)
  step_eq := by
    intro t
    symm
    apply counterConfiguration_step
    intro i
    exact look_evenlySpaced k m hk hm
      (offset (k*m) (phase alg (view k m) t)) (frames alg (view k m) t) i

@[simp] theorem execution_initial {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) :
    (execution hk hm alg).conf 0 =
      initialConfiguration (obliviousRingSystem (k*m) k .strong) alg (positions k m) :=
  counterConfiguration_zero alg (view k m) (positions k m)

theorem execution_fsync {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) :
    IsFSync (execution hk hm alg).sched := fun _ => rfl

theorem execution_fair {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) :
    (execution hk hm alg).sched.Fair := by
  intro i t
  exact ⟨t, le_rfl, Set.mem_univ i⟩

/-- Safe in the exact source sense, not merely filtered by an environment. -/
theorem execution_sourceExclusive {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : 3 ≤ k*m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) :
    SourceExclusive (execution hk hm alg) := by
  constructor
  · intro t
    exact PeriodicSafety.positions_injective (k*m)
      (PeriodicGeometry.positions_injective hk hm)
  · intro t i j hij
    exact PeriodicSafety.no_opposite_exchange (k*m) hn
      (PeriodicGeometry.positions_injective hk hm) (phase alg (view k m)) t hij

/-- The source goal fails through an actual unvisited node of one robot, even
though all robots obey the program and safety holds forever. -/
theorem execution_not_perpetual {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hn : 3 ≤ k*m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) (Excl : Prop) :
    ¬ ExclusivePerpetualGoal (execution hk hm alg).conf Excl := by
  apply PeriodicSafety.not_exclusivePerpetualGoal_of_positions (k*m) hn hk alg
    (execution hk hm alg) (positions k m) (phase alg (view k m))
  intro t i
  rfl

/-- Fixed spacing gives a concrete counterexample for every common local
algorithm, with unrestricted private state space and uniform initial state. -/
theorem spacing_counterexample {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) : Counterexample alg := by
  have hmpos : 0 < m := by omega
  have hn : 3 ≤ k*m := by
    have hmul : m ≤ k*m := by
      simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ k by omega)
    exact hm.trans hmul
  exact ⟨positions k m, PeriodicGeometry.positions_injective hk hmpos,
    execution hk hmpos alg, execution_initial hk hmpos alg,
    execution_fsync hk hmpos alg, execution_sourceExclusive hk hmpos hn alg,
    execution_not_perpetual hk hmpos hn alg _⟩

/-- The exclusive-perpetual part of Ilcinkas Lemma 1, with its recorded memory
strengthening and exact fixed-size quantifiers. -/
theorem source_periodic_exclusive_obstruction : PeriodicImpossibility := by
  intro n k h S alg
  obtain ⟨m, hm, hkm⟩ := h.spacing
  subst n
  exact spacing_counterexample h.positive hm alg

/-- Existing generated-model specialization: the adversary's native run is
allowed by the actual fault-free, no-chirality exclusive-ring environment. -/
theorem oblivious_execution_env (p : ObliviousRingProgram) (m : ℕ)
    (hk : 0 < p.robots) (hm : 0 < m) (hn : 3 ≤ p.robots*m) :
    Assumptions.Model.Topology.RingWholeView.env Models.parts_ring_exclusive_perpetual
      (n := p.robots*m) (read := Models.parts_ring_exclusive_perpetual.multiplicity.reading)
      (execution hk hm (p.toAlgorithm (p.robots*m) .strong)).toRelaxed := by
  let e := execution hk hm (p.toAlgorithm (p.robots*m) .strong)
  have hs := execution_sourceExclusive hk hm hn (p.toAlgorithm (p.robots*m) .strong)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h
  · intro t i j hij hnode
    exact hij (hs.1 t hnode)
  · exact e.noFaults
  · trivial
  · trivial
  · trivial

/-- The fixed-parameter source obstruction also defeats the actual native
all-tower-free-start task, not merely an independent paper model. -/
theorem native_periodic_task_fails (p : ObliviousRingProgram) (m : ℕ)
    (hk : 0 < p.robots) (hm : 3 ≤ m) :
    ¬ Assumptions.Model.Topology.RingWholeView.task Models.parts_ring_exclusive_perpetual p
      ⟨p.robots*m, by
        have hmul : m ≤ p.robots*m := by
          simpa only [one_mul] using
            Nat.mul_le_mul_right m (show 1 ≤ p.robots by omega)
        exact hm.trans hmul⟩ := by
  have hmpos : 0 < m := by omega
  have hn : 3 ≤ p.robots*m := by
    have hmul : m ≤ p.robots*m := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right m (show 1 ≤ p.robots by omega)
    exact hm.trans hmul
  let e := execution hk hmpos (p.toAlgorithm (p.robots*m) .strong)
  letI : Nonempty (Fin p.robots) := ⟨⟨0, hk⟩⟩
  intro htask
  have hstart : Function.Injective (positions p.robots m) :=
    PeriodicGeometry.positions_injective hk hmpos
  have hgoal := htask (positions p.robots m) hstart e.toRelaxed
    (execution_initial hk hmpos (p.toAlgorithm (p.robots*m) .strong))
    (oblivious_execution_env p m hk hmpos hn)
    (Assumptions.Family.Scheduler.Async.admitsFSync e
      (execution_fsync hk hmpos (p.toAlgorithm (p.robots*m) .strong)))
  exact execution_not_perpetual hk hmpos hn (p.toAlgorithm (p.robots*m) .strong) _ hgoal

/-- Fixed-size form: changing parameter notation does not change the source
quantifier order to failure at just one size. -/
theorem native_task_fails_fixed (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (h : PeriodicParameters w.n p.robots) :
    ¬ Assumptions.Model.Topology.RingWholeView.task Models.parts_ring_exclusive_perpetual p w := by
  obtain ⟨m, hm, hsize⟩ := h.spacing
  cases w with
  | mk n hn =>
    dsimp at hsize
    subst n
    exact native_periodic_task_fails p m h.positive hm

/-- Exact scoped impossibility in the assembled model, not a statement about a
standalone gap-word model or one failing size of a global program family. -/
theorem model_periodic_impossibility :
    ModelPeriodicImpossibility Models.model_ring_exclusive_perpetual := by
  intro n k hparams
  apply Formalization.ScopedQuestion.of_counterexamples
  intro p hp _ha _hc _hb _ht hi
  obtain ⟨w, hw⟩ := hi
  have hpteam : p.robots = k := hp
  have hwsize : w.n = n := hw.2
  have hfixed : PeriodicParameters w.n p.robots := by
    rw [hpteam, hwsize]
    exact hparams
  exact ⟨w, hw, native_task_fails_fixed p w hfixed⟩

/-- Discharge the actual generated source record in the assembled survey model. -/
theorem obligation_periodic_exclusive :
    Claims.oblivious_exploration.obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2
      Models.model_ring_exclusive_perpetual Models.model_ring_exclusive_perpetual_assumptions :=
  (modelPeriodicImpossibility_iff_periodicRingQuestion _).mp model_periodic_impossibility

/-- The fixed source class contains a genuine program and an admitted instance.
The main theorem separately constructs an allowed initialized failing execution. -/
theorem fixed_scope_inhabited (n k : ℕ) (h : PeriodicParameters n k) :
    ∃ p : Models.model_ring_exclusive_perpetual.Algo,
      (fixedScope Models.model_ring_exclusive_perpetual n k).programs p ∧
      (fixedScope Models.model_ring_exclusive_perpetual n k).inhabitedFor p := by
  let p : ObliviousRingProgram :=
    { robots := k, initPos := fun _ _ _ => 0, compute := fun _ _ => .stay }
  refine ⟨p, rfl, ⟨⟨n, h.ring⟩, ?_, rfl⟩⟩
  change 0 < k ∧ k < n
  exact ⟨h.positive, by have hs := h.sparse; omega⟩

end MobilityMatters.Survey.ObliviousExploration.PeriodicBridge
