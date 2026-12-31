module

public import MobilityMatters.Survey.ObliviousExploration.RingRoundAsyncAdapter
public import MobilityMatters.Survey.ObliviousExploration.RingAsyncMultiplicity

@[expose] public section

/-!
# Serial-event ASYNC impossibilities for every multiplicity mode

These corollaries combine the existing strong-interface counterexamples with
snapshot postprocessing. They concern the formal serial-event execution class,
not simultaneous ASYNC batches or a new independent impossibility result.
The execution-class witness below has a tower-free *start*; it asserts neither
subsequent safety nor success.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingAsyncImpossibilities

open MobilityMatters.Common MobilityMatters.Common.Async
open MobilityMatters.Assemble.GraphRobots

/-- The canonical strong counterexample is instantiated on the upgraded
algorithm, and the checked event-level simulation transfers impossibility. -/
theorem even_team_impossible {n k : ℕ} {S : Type*} {d : Multiplicity}
    (hn : 3 ≤ n) (hk : 0 < k) (heven : Even k) (hsize : k < n)
    (a : Algorithm (obliviousRingSystem n k d) S) :
    ¬ SourceOperational.AlgorithmAsyncTask .exclusivePerpetual a :=
  RingAsyncMultiplicity.impossibility_transfer .exclusivePerpetual a
    (RingRoundAsyncAdapter.source_even_team_impossible_async hn hk heven hsize
      (RingAsyncMultiplicity.upgrade a))

/-- The separate periodic obstruction retains its exact parameter predicate
and the `Type` memory universe of the underlying periodic theorem. -/
theorem periodic_impossible {n k : ℕ} {S : Type} {d : Multiplicity}
    (h : ExclusiveContracts.PeriodicParameters n k)
    (a : Algorithm (obliviousRingSystem n k d) S) :
    ¬ SourceOperational.AlgorithmAsyncTask .exclusivePerpetual a :=
  RingAsyncMultiplicity.impossibility_transfer .exclusivePerpetual a
    (RingRoundAsyncAdapter.source_periodic_impossible_async h
      (RingAsyncMultiplicity.upgrade a))

/-- A genuine allowed execution exists from an injective initial placement,
for every algorithm. This does not assert safety after initialization. -/
theorem initialized_class_nonempty {n k : ℕ} {S : Type*} {d : Multiplicity}
    (hk : 0 < k) (hkn : k < n)
    (a : Algorithm (obliviousRingSystem n k d) S) :
    ∃ pos : Fin k → ZMod n, Function.Injective pos ∧
      ∃ e : AsyncExecution (obliviousRingSystem n k d) a,
        e.c₀ = initialConfiguration (obliviousRingSystem n k d) a pos ∧
        SourceOperational.AllowedAsync e := by
  let pos : Fin k → ZMod n := fun i => (i.val : ZMod n)
  have hinj : Function.Injective pos := by
    intro i j hij
    apply Fin.ext
    have heq := (ZMod.natCast_eq_natCast_iff' i.val j.val n).mp hij
    simpa only [Nat.mod_eq_of_lt (i.isLt.trans hkn),
      Nat.mod_eq_of_lt (j.isLt.trans hkn)] using heq
  obtain ⟨e, hi, he⟩ := SourceAsyncWitness.initialized_execution_exists hk a pos
  exact ⟨pos, hinj, e, hi, he⟩

#print axioms even_team_impossible
#print axioms periodic_impossible
#print axioms initialized_class_nonempty

end MobilityMatters.Survey.ObliviousExploration.RingAsyncImpossibilities
