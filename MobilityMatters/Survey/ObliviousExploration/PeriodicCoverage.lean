module

public import MobilityMatters.Survey.ObliviousExploration.PeriodicBridge
public import MobilityMatters.Survey.ObliviousExploration.Models.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.RingSsync

@[expose] public section

/-!
# Collective coverage in the periodic ring counterexecution

Ilcinkas 2019, Lemma 1 (local PDF page 6), treats both terminating exploration
and exclusive perpetual exploration, even with arbitrary private memory. The
existing `PeriodicBridge` establishes the latter goal. Here the same initialized,
safe, fair FSYNC execution is shown to miss an entire translated copy of the
initial team placement. Reduction modulo the spacing proves that every robot
stays in residues zero and one while every specified missed node has residue two.

The source statement keeps every fixed positive pair `n,k` with `k | n` and
`2*k < n`. Its terminating component is connected to the actual native tasks of
the generated ASYNC and SSYNC ring variants. This does not prove the stronger
oblivious `k | n`, `k < n` bound when the spacing is two. It adds the other goal
of the same source lemma, rather than a new independent mathematical result.
-/

namespace MobilityMatters.Survey.ObliviousExploration.PeriodicCoverage

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration
open PeriodicGeometry PeriodicControl ExclusiveContracts

/-- Translating the initial placement by two gives the source's `k` missed nodes. -/
def missedNodes (k m : ℕ) (i : Fin k) : ZMod (k*m) :=
  PeriodicGeometry.positions k m i + 2

theorem missedNodes_injective {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Function.Injective (missedNodes k m) := by
  intro i j hij
  exact PeriodicGeometry.positions_injective hk hm (add_right_cancel hij)

/-- The residue-one and residue-two nodes are distinct whenever spacing is at
least three. Only arithmetic in `ZMod m` is used. -/
private theorem one_ne_two (m : ℕ) (hm : 3 ≤ m) : (1 : ZMod m) ≠ 2 := by
  intro heq
  have hmod : 1 % m = 2 % m := (ZMod.natCast_eq_natCast_iff' 1 2 m).mp
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using heq)
  rw [Nat.mod_eq_of_lt (show 1 < m by omega),
    Nat.mod_eq_of_lt (show 2 < m by omega)] at hmod
  omega

/-- No robot ever visits any node in the translated placement, regardless of
the Boolean phase or the robots' private state histories. -/
theorem missedNodes_never_visited {k m : ℕ} (hm : 3 ≤ m)
    (phase : ℕ → Bool) (i j : Fin k) (t : ℕ) :
    PeriodicSafety.positions (k*m) (PeriodicGeometry.positions k m) phase t i ≠
      missedNodes k m j := by
  intro heq
  have hred := congrArg (spacingReduction k m) heq
  change spacingReduction k m
      (PeriodicGeometry.positions k m i + offset (k*m) (phase t)) =
    spacingReduction k m (PeriodicGeometry.positions k m j + 2) at hred
  rw [map_add, map_add, spacingReduction_positions, spacingReduction_positions,
    zero_add, zero_add] at hred
  have htwo : spacingReduction k m (2 : ZMod (k*m)) = (2 : ZMod m) := by
    change spacingReduction k m ((2 : ℕ) : ZMod (k*m)) = ((2 : ℕ) : ZMod m)
    exact map_natCast (spacingReduction k m) 2
  rw [htwo] at hred
  cases hp : phase t with
  | false =>
    have h02 : (0 : ZMod m) = 2 := by
      simpa [hp, offset] using hred
    exact PeriodicSafety.two_ne_zero m hm h02.symm
  | true =>
    have h12 : (1 : ZMod m) = 2 := by
      simpa [hp, offset] using hred
    exact one_ne_two m hm h12

/-- The actual initialized counterexecution misses all `k` specified nodes. -/
theorem execution_misses_nodes {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S)
    (i j : Fin k) (t : ℕ) :
    ((PeriodicBridge.execution hk (by omega) alg).conf t i).1.1 ≠ missedNodes k m j :=
  missedNodes_never_visited hm (phase alg (view k m)) i j t

/-- Collective coverage fails, not merely the per-robot recurrence condition. -/
theorem execution_not_teamExplores {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) :
    ¬ TeamExplores (PeriodicBridge.execution hk (by omega) alg).conf := by
  intro hgoal
  let j : Fin k := ⟨0, hk⟩
  obtain ⟨t, i, hi⟩ := hgoal (missedNodes k m j)
  exact execution_misses_nodes hk hm alg i j t hi

/-- This execution cannot satisfy terminating exploration, irrespective of
whether its private state or its positions eventually stop changing. -/
theorem execution_not_terminating {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) :
    ¬ TerminatingGoal (PeriodicBridge.execution hk (by omega) alg).conf := by
  intro hgoal
  exact execution_not_teamExplores hk hm alg hgoal.teamExplores

/-- A source counterexample to collective coverage for one fixed ring/team.
Its initialized run and safety/fairness properties are part of the conclusion. -/
def CoverageCounterexample {n k : ℕ} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k .strong) S) : Prop :=
  ∃ start : Fin k → ZMod n, Function.Injective start ∧
    ∃ e : Execution (obliviousRingSystem n k .strong) alg,
      e.conf 0 = initialConfiguration (obliviousRingSystem n k .strong) alg start ∧
      IsFSync e.sched ∧ e.sched.Fair ∧ SourceExclusive e ∧
      ¬ TeamExplores e.conf ∧ ¬ TerminatingGoal e.conf

theorem spacing_coverage_counterexample {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m) {S : Type*}
    (alg : Algorithm (obliviousRingSystem (k*m) k .strong) S) :
    CoverageCounterexample alg := by
  have hmpos : 0 < m := by omega
  have hn : 3 ≤ k*m := by
    have hmul : m ≤ k*m := by
      simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ k by omega)
    exact hm.trans hmul
  exact ⟨PeriodicGeometry.positions k m, PeriodicGeometry.positions_injective hk hmpos,
    PeriodicBridge.execution hk hmpos alg, PeriodicBridge.execution_initial hk hmpos alg,
    PeriodicBridge.execution_fsync hk hmpos alg, PeriodicBridge.execution_fair hk hmpos alg,
    PeriodicBridge.execution_sourceExclusive hk hmpos hn alg,
    execution_not_teamExplores hk hm alg, execution_not_terminating hk hm alg⟩

/-- Ilcinkas Lemma 1's collective-coverage and terminating component, with
exact fixed-size quantifiers and unrestricted private memory. -/
theorem source_periodic_coverage_obstruction :
    ∀ n k, PeriodicParameters n k → ∀ (S : Type),
      ∀ alg : Algorithm (obliviousRingSystem n k .strong) S,
        CoverageCounterexample alg := by
  intro n k h S alg
  obtain ⟨m, hm, hkm⟩ := h.spacing
  subst n
  exact spacing_coverage_counterexample h.positive hm alg

/-- The same safe counterexecution is allowed by the terminating ring model,
which permits towers but does not require them. Scheduler choice is independent. -/
theorem terminating_execution_env (scheduler : Assumptions.Family.Scheduler.Meaning)
    (p : ObliviousRingProgram) (m : ℕ) (hk : 0 < p.robots) (hm : 0 < m) :
    Assumptions.Model.Topology.RingWholeView.env { Models.parts_ring with scheduler := scheduler }
      (n := p.robots*m) (read := Models.parts_ring.multiplicity.reading)
      (PeriodicBridge.execution hk hm (p.toAlgorithm (p.robots*m) .strong)).toRelaxed := by
  let e := PeriodicBridge.execution hk hm (p.toAlgorithm (p.robots*m) .strong)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h
  · trivial
  · exact e.noFaults
  · trivial
  · trivial
  · trivial

/-- Native terminating exploration fails on every sparse periodic fixed size.
The initialized FSYNC witness is allowed under FSYNC, SSYNC, and ASYNC. -/
theorem native_terminating_task_fails (scheduler : Assumptions.Family.Scheduler.Meaning)
    (hs : scheduler.AdmitsFSync)
    (p : ObliviousRingProgram) (m : ℕ) (hk : 0 < p.robots) (hm : 3 ≤ m) :
    ¬ Assumptions.Model.Topology.RingWholeView.task
        { Models.parts_ring with scheduler := scheduler } p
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
  let e := PeriodicBridge.execution hk hmpos (p.toAlgorithm (p.robots*m) .strong)
  let : Nonempty (Fin p.robots) := ⟨⟨0, hk⟩⟩
  intro htask
  have hstart : Function.Injective (PeriodicGeometry.positions p.robots m) :=
    PeriodicGeometry.positions_injective hk hmpos
  have hgoal := htask (PeriodicGeometry.positions p.robots m) hstart e.toRelaxed
    (PeriodicBridge.execution_initial hk hmpos (p.toAlgorithm (p.robots*m) .strong))
    (terminating_execution_env scheduler p m hk hmpos)
    (hs e
      (PeriodicBridge.execution_fsync hk hmpos (p.toAlgorithm (p.robots*m) .strong)))
  exact execution_not_terminating hk hm (p.toAlgorithm (p.robots*m) .strong) hgoal

/-- Fixed-size native form, without weakening the theorem to one failing size. -/
theorem native_terminating_task_fails_fixed
    (scheduler : Assumptions.Family.Scheduler.Meaning) (hs : scheduler.AdmitsFSync) (p : ObliviousRingProgram) (w : ObliviousRingInstance)
    (h : PeriodicParameters w.n p.robots) :
    ¬ Assumptions.Model.Topology.RingWholeView.task
        { Models.parts_ring with scheduler := scheduler } p w := by
  obtain ⟨m, hm, hsize⟩ := h.spacing
  cases w with
  | mk n hn =>
    dsimp at hsize
    subst n
    exact native_terminating_task_fails scheduler hs p m h.positive hm

/-- The actual assembled ASYNC terminating model, with fixed size/team scope. -/
theorem model_ring_periodic_impossibility : ModelPeriodicImpossibility Models.model_ring := by
  intro n k hparams
  apply Formalization.ScopedQuestion.of_counterexamples
  intro p hp _ha _hc _hb _ht hi
  obtain ⟨w, hw⟩ := hi
  have hpteam : p.robots = k := hp
  have hwsize : w.n = n := hw.2
  have hfixed : PeriodicParameters w.n p.robots := by
    rw [hpteam, hwsize]
    exact hparams
  exact ⟨w, hw, native_terminating_task_fails_fixed
    Assumptions.Family.Scheduler.Async.meaning Assumptions.Family.Scheduler.Async.admitsFSync p w hfixed⟩

/-- The actual assembled SSYNC terminating model, with fixed size/team scope. -/
theorem model_ring_ssync_periodic_impossibility :
    ModelPeriodicImpossibility Models.model_ring_ssync := by
  intro n k hparams
  apply Formalization.ScopedQuestion.of_counterexamples
  intro p hp _ha _hc _hb _ht hi
  obtain ⟨w, hw⟩ := hi
  have hpteam : p.robots = k := hp
  have hwsize : w.n = n := hw.2
  have hfixed : PeriodicParameters w.n p.robots := by
    rw [hpteam, hwsize]
    exact hparams
  exact ⟨w, hw, native_terminating_task_fails_fixed
    Assumptions.Family.Scheduler.SSync.meaning Assumptions.Family.Scheduler.SSync.admitsFSync p w hfixed⟩

/-- Both terminating classes contain an actual program and admitted input.
Their admission, team and size fields agree with the already inhabited
exclusive class; no successful solver inside an impossible class is asserted. -/
theorem terminating_fixed_scopes_inhabited (n k : ℕ) (h : PeriodicParameters n k) :
    (∃ p : Models.model_ring.Algo,
      (fixedScope Models.model_ring n k).programs p ∧
      (fixedScope Models.model_ring n k).inhabitedFor p) ∧
    (∃ p : Models.model_ring_ssync.Algo,
      (fixedScope Models.model_ring_ssync n k).programs p ∧
      (fixedScope Models.model_ring_ssync n k).inhabitedFor p) := by
  have hw := PeriodicBridge.fixed_scope_inhabited n k h
  exact ⟨hw, hw⟩

end MobilityMatters.Survey.ObliviousExploration.PeriodicCoverage
