module

public import MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract

@[expose] public section

/-!
# Fair computations as a probability-one sample space

The RR-6838 scheduler is defined as a predicate on computations. The adaptive
trap policy is nonanticipating but has unfair null streams. Restricting its
sample space to fair computations gives a probability measure whose inclusion
into the full stream space has exactly the original independent fair-coin law.
Thus no probability is renormalized or coin bias introduced, and every admitted
sample is fair and nonterminal.

This matches the literal predicate-style fairness interpretation. A stronger
requirement that one executable policy be fair on every raw stream remains
different, as proved by `trap_not_pathwise_fair`. No source/native program
equivalence or journal-version theorem is inferred from this distinction.
-/

namespace MobilityMatters.Survey.ObliviousExploration.ProbabilisticFairStreams

open MeasureTheory
open MobilityMatters.Theorems.RingProbabilisticTime
open MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract

/-- Exactly the streams whose actual selected actors satisfy source fairness. -/
abbrev FairStream (L : ℕ) := {coin : CoinStream // (trapComputation L coin).Fair}

/-- Pull the original law back to the fair set. It already has full mass;
there is no division by a conditioning probability. -/
noncomputable def fairStreamLaw (L : ℕ) : Measure (FairStream L) :=
  fairCoins.comap Subtype.val

/-- The full joint coin law is unchanged, including all finite-dimensional
distributions and independence. No future-coin-dependent actor is added. -/
theorem map_fairStreamLaw (L : ℕ) (hL : 2 ≤ L) :
    (fairStreamLaw L).map (Subtype.val : FairStream L → CoinStream) = fairCoins := by
  unfold fairStreamLaw
  exact (map_comap_subtype_coe (trap_fair_measurable L) fairCoins).trans
    (Measure.restrict_eq_self_of_ae_mem (trap_fair_ae L hL))

/-- The restricted sample law is a genuine probability measure. -/
theorem fairStreamLaw_probability (L : ℕ) (hL : 2 ≤ L) :
    IsProbabilityMeasure (fairStreamLaw L) := by
  constructor
  have hm := congrArg (fun μ : Measure CoinStream => μ Set.univ) (map_fairStreamLaw L hL)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at hm
  simpa only [Set.preimage_univ, measure_univ] using hm

/-- Every admitted sample is fair and never reaches a terminal configuration,
not merely one witness execution or an almost-everywhere assertion. -/
theorem every_fairStream_is_fair_and_nonterminal (L : ℕ) (hL : 2 ≤ L)
    (coin : FairStream L) :
    (trapComputation L coin.val).Fair ∧
      ¬ ∃ t, Terminal ((trapComputation L coin.val).conf t).g := by
  refine ⟨coin.property, ?_⟩
  rintro ⟨t, ht⟩
  exact not_terminal L hL coin.val t ht

/-- On the fair sample space the probability of reaching a terminal
configuration is still zero. This is the 2009 report's specific trapped rule,
not an impossibility for every four-robot randomized algorithm. -/
theorem fairStream_terminal_probability_zero (L : ℕ) (hL : 2 ≤ L) :
    fairStreamLaw L {coin : FairStream L |
      ∃ t, Terminal ((trapComputation L coin.val).conf t).g} = 0 := by
  have hempty : {coin : FairStream L |
      ∃ t, Terminal ((trapComputation L coin.val).conf t).g} = ∅ := by
    ext coin
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact (every_fairStream_is_fair_and_nonterminal L hL coin).2
  rw [hempty, measure_empty]

/-- The source policy remains causal on the restricted sample space: equal
past coins yield the same actor for the next activation. -/
theorem fairStream_policy_nonanticipating (L : ℕ) (coin other : FairStream L)
    (t : ℕ) (h : ∀ s < t, coin.val s = other.val s) :
    (trapComputation L coin.val).robot t = (trapComputation L other.val).robot t :=
  phase_prefix_congr coin.val other.val t h

end MobilityMatters.Survey.ObliviousExploration.ProbabilisticFairStreams
