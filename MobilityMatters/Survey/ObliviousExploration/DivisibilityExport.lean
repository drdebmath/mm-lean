module

public import MobilityMatters.Survey.ObliviousExploration.PeriodicObliviousTermination
public import MobilityMatters.Formalization.RingScopes
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingSsync

@[expose] public section

/-!
# Exact generated exports of the terminating divisibility obstruction

These are two survey records for Flocchini et al. 2013, Lemma 2.1, not two
independent mathematical results. Each fixes every applicable size and team
before quantifying over programs. The native endpoint supplies a tower-free
start and an initialized fair FSYNC counterexecution, including spacing two.

The existing ASYNC task is a round-trace restriction. A failing FSYNC execution
is a genuine source witness for both schedulers; these negative exports do not
certify that restricted interface for positive ASYNC source algorithms.
-/

namespace MobilityMatters.Survey.ObliviousExploration.DivisibilityExport

open MobilityMatters.Formalization
open MobilityMatters.Survey.ObliviousExploration
open PeriodicObliviousTermination

/-- The source/native fixed-parameter contract and cycle-free generated
statement have exactly the same quantifiers and admitted size/team scope. -/
theorem native_contract_iff (M : Model) :
    ModelDivisibilityImpossibility M ↔ DivisibilityRingQuestion M := by
  constructor
  · intro h n k hn hk hd hs
    exact h n k ⟨hn, hk, hd, hs⟩
  · intro h n k hp
    exact h n k hp.ring hp.positive hp.divides hp.smaller

/-- Exact ASYNC source record, with its actual generated declaration. -/
theorem obligation_ring :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_2
      Models.model_ring Models.model_ring_assumptions :=
  (native_contract_iff _).mp model_ring_divisibility_impossibility

/-- Exact SSYNC source record; the same source theorem covers this scheduler. -/
theorem obligation_ring_ssync :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_ssync_2
      Models.model_ring_ssync Models.model_ring_ssync_assumptions :=
  (native_contract_iff _).mp model_ring_ssync_divisibility_impossibility

end MobilityMatters.Survey.ObliviousExploration.DivisibilityExport
