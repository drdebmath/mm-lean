module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.System
public import MobilityMatters.Survey.ObliviousExploration.Goal
public import MobilityMatters.Formalization.SourceScopes

@[expose] public section

/-!
# Fixed-parameter exclusive-ring impossibility contracts

This source contract retains the order forall n,k; forall algorithm; exists a
failing initialized run. It is stronger than failure of one family at one size.
It permits arbitrary private state, but no identifiers, lights or persistent
compass. At each activation the anonymous rooted ring view has either orientation.
The source/native bridge is implemented in `PeriodicBridge.lean`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.ExclusiveContracts
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Common

/-- The source's sparse periodic case. The division condition is `2*k<n`,
not natural-number division `k<n/2`, which would lose odd boundary cases. -/
structure PeriodicParameters (n k : ℕ) : Prop where
  ring : 3 ≤ n
  positive : 0 < k
  divides : k ∣ n
  sparse : 2 * k < n

/-- Factorization with a gap of at least two empty nodes. -/
theorem PeriodicParameters.spacing {n k : ℕ} (h : PeriodicParameters n k) :
    ∃ m : ℕ, 3 ≤ m ∧ k * m = n := by
  obtain ⟨m, hm⟩ := h.divides
  refine ⟨m, ?_, hm.symm⟩
  by_contra hsmall
  have hm2 : m ≤ 2 := by omega
  have hle := Nat.mul_le_mul_left k hm2
  rw [← hm] at hle
  have hs := h.sparse
  omega

/-- Exact source safety on node-boundary observations: distinct nodes and no
opposite-direction exchange of the same edge. This does not use the stronger
existing graph `EdgeExclusive` predicate that also forbids endpoint handoff. -/
def SourceExclusive {n k : ℕ} {S : Type*}
    {alg : Algorithm (obliviousRingSystem n k .strong) S}
    (e : Execution (obliviousRingSystem n k .strong) alg) : Prop :=
  (∀ t, Function.Injective (fun i => (e.conf t i).1.1)) ∧
    ∀ t i j, i ≠ j →
      ¬ ((e.conf (t+1) i).1.1 = (e.conf t j).1.1 ∧
         (e.conf (t+1) j).1.1 = (e.conf t i).1.1)

/-- A concrete source counterexample for one fixed ring and team, with arbitrary
private memory. Initial states are those of the one common algorithm. -/
def Counterexample {n k : ℕ} {S : Type*}
    (alg : Algorithm (obliviousRingSystem n k .strong) S) : Prop :=
  ∃ start : Fin k → ZMod n, Function.Injective start ∧
    ∃ e : Execution (obliviousRingSystem n k .strong) alg,
      e.conf 0 = initialConfiguration (obliviousRingSystem n k .strong) alg start ∧
      MobilityMatters.Schedule.IsFSync e.sched ∧
      SourceExclusive e ∧
      ¬ ExclusivePerpetualGoal e.conf (SourceExclusive e)

/-- The full recorded fixed-parameter statement, including the memory-enabled
strengthening. This is a proposition to prove, not an assumed theorem. -/
def PeriodicImpossibility : Prop :=
  ∀ n k, PeriodicParameters n k → ∀ (S : Type),
    ∀ alg : Algorithm (obliviousRingSystem n k .strong) S, Counterexample alg

/-- The result's class fixes size and team before quantifying over programs. -/
def fixedScope (M : Formalization.Model) (n k : ℕ) : Formalization.ClaimScope M :=
  Formalization.fixedSizeTeamScope M n k

/-- The generated-model reading, preserving every applicable fixed pair. -/
def ModelPeriodicImpossibility (M : Formalization.Model) : Prop :=
  ∀ n k, PeriodicParameters n k →
    Formalization.ScopedQuestion M (fixedScope M n k) .finite .finite .finite .finite

/-- The cycle-free generated statement is exactly the native fixed-parameter contract. -/
theorem modelPeriodicImpossibility_iff_periodicRingQuestion (M : Formalization.Model) :
    ModelPeriodicImpossibility M ↔ Formalization.PeriodicRingQuestion M := by
  constructor
  · intro h n k hn hk hd hs
    exact h n k ⟨hn, hk, hd, hs⟩
  · intro h n k hp
    exact h n k hp.ring hp.positive hp.divides hp.sparse

end MobilityMatters.Survey.ObliviousExploration.ExclusiveContracts
