module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeEnabled
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeNativeGap
public import MobilityMatters.Survey.ObliviousExploration.RingBatchFairness

@[expose] public section

/-!
# Fresh progress of the corrected program in actual asynchronous batches

For every fair initialized batch execution, an exclusive configuration on a
ring whose size is not divisible by three cannot persist forever. The proof
uses the actual anonymous count view, independently varying local frames,
and fresh Look/Compute/Move cycles derived from the batch engine's fairness.
No gap simulation or progress assumption is supplied by the caller.

This is a source Task building block. Preservation of exclusivity
(`CorrectedThreeSafety`), convergence to a legitimate configuration
(`CorrectedThreeConvergence`) and fair traversal of its two chiral cycles
(`CorrectedThreeFairCycle`) complete the theorem in `CorrectedThreeSource`.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). It is imported by `CorrectedThreeConvergence`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Survey.ObliviousExploration

/-- A physically exclusive state of a fair actual execution cannot become a
permanent configuration. A robot enabled in every local frame finishes any
old cycle and takes a fresh Look before the contradiction-producing Move. -/
theorem fair_not_static_exclusive {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity)
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool)
    (hf : RingAsyncBatches.Fair (program.toAlgorithm n d) cfg active frames)
    (T : ℕ)
    (hinj : Function.Injective (fun i =>
      ((RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames T).core.conf i).1.1)) :
    ¬ (∀ u≥T, (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames u).core.conf =
      (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames T).core.conf) := by
  let e := RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames
  let pos : Fin 3 → ZMod n := fun i => ((e T).core.conf i).1.1
  obtain ⟨g,base,σ,hpos⟩ := exists_gap_representation (by omega : 3≤n) pos hinj
  obtain ⟨i,hi⟩ := some_robot_enabled hn hdiv g
  have hen : ∀ b : Bool, program.compute n ((obliviousRingSystem n 3 d).look
      (fun _ => b) (fun j => ((e T).core.conf j).1) (σ i)) ≠ .stay := by
    intro b
    change compute n ((obliviousRingSystem n 3 d).look (fun _ : Fin 3 => b)
      (fun j => (pos j, ())) (σ i)) ≠ .stay
    rw [nativeLook_of_representation d pos g base σ hpos]
    change compute n (reading (frameGaps g i b)) ≠ .stay
    intro hstay
    have hphysical : framedCommand g i b = .stay :=
      (physicalCommand_eq_stay_iff b _).mpr hstay
    exact hi ((framedCommand_eq_stay_iff g i b).mp hphysical)
  intro hstatic
  exact RingAsyncBatches.fair_not_static program (by omega : 3≤n)
    cfg active frames hf T (σ i) hen hstatic

/-- Every exclusive suffix of an actual fair execution contains a physical
configuration change after every time threshold. -/
theorem fair_physical_changes_cofinal {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity)
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool)
    (hf : RingAsyncBatches.Fair (program.toAlgorithm n d) cfg active frames)
    (T : ℕ)
    (hinj : Function.Injective (fun i =>
      ((RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames T).core.conf i).1.1)) :
    ∃ u≥T, (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames u).core.conf ≠
      (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames T).core.conf := by
  by_contra hnone
  push Not at hnone
  exact fair_not_static_exclusive hn hdiv d cfg active frames hf T hinj hnone

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
