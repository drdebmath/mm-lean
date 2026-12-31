module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeBatchInvariant

@[expose] public section

/-!
# Source safety for every simultaneous asynchronous batch execution

Tower-free arbitrary starts remain tower-free and no two robots exchange their
nodes across a batch. Both are proved as postconditions of the actual shared
engine. Neither safety condition restricts the scheduler or the environment.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). It is imported by `CorrectedThreeConvergence`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

theorem step_no_exchange {n : ℕ} (hn : 10≤n) {d : Multiplicity}
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (active : Set (Fin 3)) (frames : Fin 3 → Bool) (hs : BatchInvariant σ s)
    (i j : Fin 3) (hij : i≠j) :
    ¬ (((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf i).1.1 =
        (s.core.conf j).1.1 ∧
      ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf j).1.1 =
        (s.core.conf i).1.1) := by
  obtain ⟨hcache,g,base,hpos,hpending⟩ := hs
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  let cmds : Fin 3 → RingStep := fun k => batchCommand s active (σ k)
  have hc : PhysicalBatchEligible g cmds := by
    intro k hne
    exact batchCommand_eligible g σ s active hpending k hne
  have hsep : i≠j := fun h => hij (congrArg σ h)
  intro hex
  obtain ⟨he1,he2⟩ := hex
  change (_ : ZMod n) = _ at he1 he2
  have hb1 := batch_positions s active frames hcache (σ i)
  have hb2 := batch_positions s active frames hcache (σ j)
  change (_ : ZMod n) = _ at hb1 hb2
  have hx1 : RingAsyncBatches.applyCommand (positions g base i) true (cmds i) =
      positions g base j := by
    rw [congrFun hpos i, congrFun hpos j]
    exact hb1.symm.trans he1
  have hx2 : RingAsyncBatches.applyCommand (positions g base j) true (cmds j) =
      positions g base i := by
    rw [congrFun hpos j, congrFun hpos i]
    exact hb2.symm.trans he2
  exact simultaneous_no_exchange hn g base cmds hc i j hsep ⟨hx1,hx2⟩

/-- Every initialized actual source execution of the corrected program is
safe, including arbitrary mixed phase products, stale views and changing
frames. No fairness is necessary for this safety theorem. -/
theorem source_batch_safety {n : ℕ} (hn : 10≤n) (d : Multiplicity)
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (hinj : Function.Injective (fun i => (cfg i).1.1))
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool) :
    SourceOperational.Safety
      (fun t => (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t).core.conf) := by
  obtain ⟨σ,hs⟩ := trace_batchInvariant hn d cfg hinj active frames
  constructor
  · intro t
    exact batchInvariant_exclusive σ _ (hs t)
  · intro t i j hij
    exact step_no_exchange hn σ _ (active t) (frames t) (hs t) i j hij

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
