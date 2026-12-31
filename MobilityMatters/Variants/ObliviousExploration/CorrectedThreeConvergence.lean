module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeSafety
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeTask
public import MobilityMatters.Survey.ObliviousExploration.RingRankProgress

@[expose] public section

/-!
# Arbitrary-start convergence in actual asynchronous batches

The gap witnesses below are extracted from the proved execution invariant.
Uniqueness of the native reading identifies witnesses obtained independently
at different proof steps. No trajectory simulation is a theorem premise.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). They are also the non-vacuity witness of the Blin lower-bound rows in `GeneratedRing`. It is imported by `CorrectedThreeFairCycle` and `CorrectedThreeSource`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-- Gap readings are determined by positions: if the position tuples built from gaps `g` at `base` and from gaps `h` at `other` coincide, then `g = h`. The base nodes agree (evaluate at robot 0), and the ring counts of the two position tuples agree, so injectivity of the native reading gives equality of the gaps. -/
theorem positions_gaps_unique {n : ℕ} (g h : Gaps n) (base other : ZMod n)
    (he : positions g base = positions h other) : g=h := by
  have hb : base=other := by simpa [positions] using congrFun he 0
  subst other
  apply reading_injective
  funext x
  rw [← ringCount_positions g base x, ← ringCount_positions h base x, he]

/-- A gap witness for the robot order `σ` in state `s`: gaps `gaps` and a base node `base` whose position tuple equals the actual node of robot `σ i` for each `i`, together with the proof that the pending commands of `s` are eligible for those gaps (`PendingEligible`). -/
structure GapWitness {n : ℕ} {d : Multiplicity}
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit) where
  gaps : Gaps n
  base : ZMod n
  positions_eq : positions gaps base = fun i => (s.core.conf (σ i)).1.1
  pending : PendingEligible gaps σ s

/-- A chosen gap witness extracted from the batch invariant `hs` for `σ` at `s`. It is picked non-constructively with `Classical.choice`; `GapWitness.unique` shows its gaps do not depend on the choice. -/
noncomputable def gapWitness {n : ℕ} {d : Multiplicity}
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (hs : BatchInvariant σ s) : GapWitness σ s :=
  Classical.choice (by
    obtain ⟨_hc,g,base,hpos,hpending⟩ := hs
    exact ⟨⟨g,base,hpos,hpending⟩⟩)

/-- Any two gap witnesses for the same order `σ` and state `s` have the same gaps. Both position tuples equal the actual positions, so `positions_gaps_unique` applies. -/
theorem GapWitness.unique {n : ℕ} {d : Multiplicity}
    {σ : Equiv.Perm (Fin 3)} {s : RingAsyncBatches.State n 3 d Unit}
    (a b : GapWitness σ s) : a.gaps=b.gaps :=
  positions_gaps_unique a.gaps b.gaps a.base b.base
    (a.positions_eq.trans b.positions_eq.symm)

/-- If the batch step starts from a cache-valid state and every robot's batch command is `stay`, then the configuration is unchanged by `RingAsyncBatches.step`. Positions are unchanged by `batch_positions` and the remaining components are `Unit`, hence subsingletons. -/
theorem batch_stays_conf {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (active : Set (Fin 3))
    (frames : Fin 3 → Bool) (hs : RingAsyncBatches.CacheValid program s)
    (hstay : ∀i, batchCommand s active i=.stay) :
    (RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf=s.core.conf := by
  funext i
  apply Prod.ext
  · apply Prod.ext
    · have hp := batch_positions s active frames hs i
      simpa only [hstay i,RingAsyncBatches.applyCommand] using hp
    · exact @Subsingleton.elim Unit inferInstance _ _
  · exact @Subsingleton.elim Unit inferInstance _ _

/-- One asynchronous batch step never increases the convergence rank of the gap witness, and strictly decreases it when the configuration changes. Hypotheses: `10 ≤ n`, the batch invariant `hs`, witnesses `old` for the state and `next` for the stepped state, and `hfinal`, that the new gaps are not yet legitimate. The proof turns the batch commands into a simultaneous move of the old gaps, applies `simultaneous_dynamics`, and identifies the resulting gaps with `next.gaps` by `positions_gaps_unique`. -/
theorem gapWitness_step_rank {n : ℕ} (hn : 10≤n) {d : Multiplicity}
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (active : Set (Fin 3)) (frames : Fin 3 → Bool)
    (hs : BatchInvariant σ s) (old : GapWitness σ s)
    (next : GapWitness σ (RingAsyncBatches.step (program.toAlgorithm n d) active frames s))
    (hfinal : ¬Legitimate next.gaps.first next.gaps.middle next.gaps.last) :
    convergenceRank n next.gaps.first next.gaps.middle next.gaps.last ≤
      convergenceRank n old.gaps.first old.gaps.middle old.gaps.last ∧
    ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf≠s.core.conf →
      convergenceRank n next.gaps.first next.gaps.middle next.gaps.last <
        convergenceRank n old.gaps.first old.gaps.middle old.gaps.last) := by
  let cmds : Fin 3 → RingStep := fun i => batchCommand s active (σ i)
  have hc : PhysicalBatchEligible old.gaps cmds := by
    intro i hne
    exact batchCommand_eligible old.gaps σ s active old.pending i hne
  obtain ⟨g',base',hpos,_hretain,_hempty,_hlegit,hrank⟩ :=
    simultaneous_dynamics hn old.gaps old.base cmds hc
  have hnewpos : positions g' base' = fun i =>
      ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf (σ i)).1.1 := by
    funext i
    have hpoint := congrFun hpos i
    rw [congrFun old.positions_eq i] at hpoint
    have hb := batch_positions s active frames hs.1 (σ i)
    change (_ : ZMod n) = _ at hb
    exact hpoint.trans hb.symm
  have heq : g'=next.gaps := positions_gaps_unique g' next.gaps base' next.base
    (hnewpos.trans next.positions_eq.symm)
  subst g'
  obtain ⟨hle,hlt⟩ := hrank hfinal
  refine ⟨hle,?_⟩
  intro hchange
  apply hlt
  by_contra hnone
  have hnone' : ∀i, cmds i=.stay := by
    simpa only [not_exists,not_not] using hnone
  have hall : ∀i, batchCommand s active i=.stay := by
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact hnone' j
  exact hchange (batch_stays_conf s active frames hs.1 hall)

/-- Every fair initialized source execution from every tower-free start
reaches a legitimate three-robot configuration. Stale snapshots, mixed phase
products, and independent changing local frames are all quantified over. -/
theorem source_eventually_legitimate_invariant {n : ℕ} (hn : 10≤n) (hdiv : ¬3∣n)
    (d : Multiplicity)
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (hinj : Function.Injective (fun i => (cfg i).1.1))
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool)
    (hf : RingAsyncBatches.Fair (program.toAlgorithm n d) cfg active frames) :
    ∃ (t : ℕ) (g : Gaps n) (base : ZMod n) (σ : Equiv.Perm (Fin 3)),
      positions g base = (fun i =>
        ((RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t).core.conf (σ i)).1.1) ∧
      PendingEligible g σ (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t) ∧
      (∀ u, BatchInvariant σ (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames u)) ∧
      Legitimate g.first g.middle g.last := by
  obtain ⟨σ,hs⟩ := trace_batchInvariant hn d cfg hinj active frames
  let e := RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames
  let w := fun t => gapWitness σ (e t) (hs t)
  let rank := fun t => convergenceRank n (w t).gaps.first (w t).gaps.middle (w t).gaps.last
  let success := fun t => Legitimate (w t).gaps.first (w t).gaps.middle (w t).gaps.last
  have hd (t : ℕ) (hf' : ¬success (t+1)) :
      rank (t+1)≤rank t ∧ ((e (t+1)).core.conf≠(e t).core.conf → rank (t+1)<rank t) :=
    gapWitness_step_rank hn σ (e t) (active t) (frames t) (hs t) (w t) (w (t+1)) hf'
  have hex := RingRankProgress.reaches_of_rank (fun t => (e t).core.conf) rank success
    (fun t _hcur hnext => (hd t hnext).1)
    (fun t _hcur hnext => (hd t hnext).2)
    (fun T _hnever => fair_physical_changes_cofinal hn hdiv d cfg active frames hf T
      (batchInvariant_exclusive σ (e T) (hs T)))
  obtain ⟨t,ht⟩ := hex
  exact ⟨t,(w t).gaps,(w t).base,σ,(w t).positions_eq,(w t).pending,hs,ht⟩

/-- Geometric form of arbitrary-start source convergence. -/
theorem source_eventually_legitimate {n : ℕ} (hn : 10≤n) (hdiv : ¬3∣n)
    (d : Multiplicity)
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (hinj : Function.Injective (fun i => (cfg i).1.1))
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool)
    (hf : RingAsyncBatches.Fair (program.toAlgorithm n d) cfg active frames) :
    ∃ (t : ℕ) (g : Gaps n) (base : ZMod n) (σ : Equiv.Perm (Fin 3)),
      positions g base = (fun i =>
        ((RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t).core.conf (σ i)).1.1) ∧
      Legitimate g.first g.middle g.last := by
  obtain ⟨t,g,base,σ,hpos,_hpending,_hinvariant,hlegit⟩ :=
    source_eventually_legitimate_invariant hn hdiv d cfg hinj active frames hf
  exact ⟨t,g,base,σ,hpos,hlegit⟩

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
