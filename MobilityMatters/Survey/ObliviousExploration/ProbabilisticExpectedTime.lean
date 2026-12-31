module

public import MobilityMatters.Survey.ObliviousExploration.ProbabilisticFairStreams
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
# The trapped report algorithm has infinite expected termination time

RR-6838 Section 2 requires finite expected termination. The stopping time below
is the shared `Measures.firstTime` when a terminal configuration is reached and
infinity otherwise. Its expectation is the nonnegative Lebesgue integral under
the actual independent fair-coin law, or under the unchanged law represented
on the fair-computation sample space. No declared integer time bound is used.

Only the specific report algorithm's rule-4(c) trap is analyzed. There is no
four-robot solvability impossibility and no claim about the unread journal text.
-/

namespace MobilityMatters.Survey.ObliviousExploration.ProbabilisticExpectedTime

open Classical MeasureTheory
open scoped ENNReal
open MobilityMatters.Theorems.RingProbabilisticTime
open MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract
open MobilityMatters.Survey.ObliviousExploration.ProbabilisticFairStreams

/-- Actual first terminal round, with infinity when no such round exists. -/
noncomputable def terminationTime (L : ℕ) (coin : CoinStream) : ℝ≥0∞ :=
  if h : ∃ t, Terminal ((trapComputation L coin).conf t).g then
    (MobilityMatters.Measures.firstTime
      (P := fun c : Conf (4 * L + 3) => Terminal c.g)
      (c := (trapComputation L coin).conf) h : ℝ≥0∞)
  else ∞

theorem terminationTime_eq_top (L : ℕ) (hL : 2 ≤ L) (coin : CoinStream) :
    terminationTime L coin = ∞ := by
  have hn : ¬ ∃ t, Terminal ((trapComputation L coin).conf t).g := by
    rintro ⟨t, ht⟩
    exact not_terminal L hL coin t ht
  unfold terminationTime
  rw [dite_eq_right hn]

/-- The expected stopping time is genuinely infinite under independent coins. -/
theorem expected_terminationTime_eq_top (L : ℕ) (hL : 2 ≤ L) :
    (∫⁻ coin : CoinStream, terminationTime L coin ∂fairCoins) = ∞ := by
  simp_rw [terminationTime_eq_top L hL]
  simp

/-- Restricting the sample space to the probability-one fair set changes
neither the coin law nor the infinite expected stopping time. -/
theorem expected_fair_terminationTime_eq_top (L : ℕ) (hL : 2 ≤ L) :
    (∫⁻ coin : FairStream L, terminationTime L coin.val ∂fairStreamLaw L) = ∞ := by
  have := fairStreamLaw_probability L hL
  simp_rw [terminationTime_eq_top L hL]
  simp

/-- Complete probabilistic trap packet in the report's predicate-style fair
computation model: a genuine unchanged independent coin law, source-legal
initial states and policy, fairness of every admitted sample, no terminal
configuration, and infinite expected stopping time. The underlying rule is the
report's already formalized rule 4(c); no generated program bridge is claimed. -/
theorem report_trap_contract (L : ℕ) (hL : 2 ≤ L) :
    IsProbabilityMeasure (fairStreamLaw L) ∧
    (fairStreamLaw L).map (Subtype.val : FairStream L → CoinStream) = fairCoins ∧
    (∀ coin : FairStream L,
      ((trapComputation L coin.val).conf 0).Towerless ∧
      TrapSched L (trapComputation L coin.val) ∧
      (trapComputation L coin.val).Fair ∧
      ¬ ∃ t, Terminal ((trapComputation L coin.val).conf t).g) ∧
    (∫⁻ coin : FairStream L, terminationTime L coin.val ∂fairStreamLaw L) = ∞ := by
  refine ⟨fairStreamLaw_probability L hL, map_fairStreamLaw L hL, ?_,
    expected_fair_terminationTime_eq_top L hL⟩
  intro coin
  exact ⟨trapConf_towerless L hL coin.val 0,
    trapComputation_sched L hL coin.val, coin.property,
    (every_fairStream_is_fair_and_nonterminal L hL coin).2⟩

end MobilityMatters.Survey.ObliviousExploration.ProbabilisticExpectedTime
