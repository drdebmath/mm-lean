module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeConvergence
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeFairCycle

@[expose] public section

/-!
# Corrected three-robot exclusive perpetual exploration

The source contract quantifies over every tower-free placement and every fair
simultaneous asynchronous phase schedule, with independently changing local
frames and retained stale snapshots. Safety is a proved conclusion.

This endpoint composes arbitrary-start convergence, fair traversal of both
chiral legitimate cycles, and node/opposite-edge safety. It uses the corrected
RC5 of Bérard et al. (2016), with no common chirality or robot memory.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (a), proof of generated rows. `correctedThree_sourceTask`
(for every multiplicity mode) is transferred to fair round schedules by
`Survey.ObliviousExploration.GeneratedRing.correctedThree_fair_round`, giving
`GeneratedRing.correctedThree_solves` and `exclusive_met` over the exact generated model
`Models.model_ring_exclusive_perpetual`. These are the bridges to
`Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record
`oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal`
(`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and
`blin_generated`, i.e. record `.../result/Blin2010Exclusive`
(`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`; Blin's own algorithm is not
correct under ASYNC, so the row's existential claim is discharged by the corrected program).
`exclusive_met` is also the non-vacuity witness of the Blin lower-bound rows in
`GeneratedRing`. Other users: `SerialBatchAdapter.correctedThree_algorithmAsyncTask` and
`RepairedThreeWitness.correctedThree_repaired`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-- The corrected published algorithm solves the actual asynchronous source
task with three robots, for either weak or strong multiplicity detection. -/
theorem correctedThree_sourceTask {n : ℕ} (hn : 10≤n) (hdiv : ¬3∣n)
    (d : Multiplicity) :
    RingAsyncBatches.Task .exclusivePerpetual (program.toAlgorithm n d) := by
  intro pos hinj active frames hf
  let cfg := initialConfiguration (obliviousRingSystem n 3 d) (program.toAlgorithm n d) pos
  have hcfg : Function.Injective (fun i => (cfg i).1.1) := hinj
  obtain ⟨T,g,base,σ,hpos,_hpend,hinvariant,hlegit⟩ :=
    source_eventually_legitimate_invariant hn hdiv d cfg hcfg active frames hf
  constructor
  · exact fair_legitimate_cycle_per_robot hn hdiv d cfg active frames hf T g base σ
      hpos hinvariant hlegit
  · exact source_batch_safety hn d cfg hcfg active frames

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
