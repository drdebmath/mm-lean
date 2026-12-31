module

public import MobilityMatters.Survey.ObliviousExploration.Proofs
public import MobilityMatters.Survey.ObliviousExploration.Models.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.RingSsync
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.Ring
public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingSsync

@[expose] public section

/-!
# Shared model references for oblivious exploration

The generated survey models are the source of the recorded axis values. The paper proofs for
ring exploration use the more explicit `RingAlgo` and `paperRingModel` in
`Survey.ObliviousExploration.Proofs`; that model records the paper's full-ring view, tower-free
start, adversarial choice of start, and the synchronous executions used for the lower bounds.
The variant modules that import this file state the paper lower bounds in `paperRingModel`. The
generated rows themselves are proved over the exact generated models elsewhere
(`Survey/ObliviousExploration/GeneratedRing.lean`, `Survey/ObliviousExploration/DivisibilityExport.lean`);
this file transfers nothing to the generated model.

This file re-exports the family model and the paper's ring model so its variants share one
reference instead of defining another ring protocol or another assembled survey model.

## Survey linkage (artifact audit, hub task 337, 21 Nov 2026)

Classification **(b) supporting file**. Users: `Variants/ObliviousExploration/Ring.lean` and
`RingSsync.lean`. `RingRandomizedSsync.lean` imports this module but uses none of its
declarations. It bears on no result row itself; it checks the
recorded axes of the variants `ring` and `ring-ssync` (`ring_assumptions_are_survey_record`,
`ringSsync_assumptions_are_survey_record` against `Claims.oblivious_exploration.assumptions_ring`
and `assumptions_ring_ssync`).
-/

namespace MobilityMatters.Variants.ObliviousExploration.Model

/-- The generated survey model for the rings, ASYNC, terminating variant. -/
noncomputable abbrev ring := MobilityMatters.Survey.ObliviousExploration.Models.model_ring

/-- The generated survey model for the rings, SSYNC, terminating variant. -/
noncomputable abbrev ringSsync := MobilityMatters.Survey.ObliviousExploration.Models.model_ring_ssync

/-- The paper's lower-bound model restricted to a family of ring sizes. It quantifies over
algorithms with a fixed team size and uses the synchronous sub-scheduler identified in the
source proof. -/
abbrev paperRing (asm : MobilityMatters.Formalization.Assumptions) (P : ℕ → Prop) :=
  MobilityMatters.Survey.ObliviousExploration.Proofs.paperRingModel asm P

theorem ring_assumptions_are_survey_record :
    ring.assumptions = Claims.oblivious_exploration.assumptions_ring :=
  MobilityMatters.Survey.ObliviousExploration.Models.model_ring_assumptions

theorem ringSsync_assumptions_are_survey_record :
    ringSsync.assumptions =
      Claims.oblivious_exploration.assumptions_ring_ssync :=
  MobilityMatters.Survey.ObliviousExploration.Models.model_ring_ssync_assumptions

end MobilityMatters.Variants.ObliviousExploration.Model
