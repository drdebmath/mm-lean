module

public import MobilityMatters.Theorems.RingProbabilisticTime
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

/-!
# Probability and fairness of the four-robot trap policy

Source: Devismes--Petit--Tixeuil, INRIA RR-6838 (2009), Section 2,
printed pp. 5--7, and Algorithm 2, rule 4(c). The locally available PDF is the
report, not the 2013 journal article. The report uses atomic LCM cycles, exact
multiplicities, every tower-free start, every-path coverage, and finite expected
termination. Its scheduler is a predicate whose admitted computations are fair.

The existing `RingProbabilisticTime` development proves that the trap never
reaches a terminal configuration for any coin stream, and that it is fair when
the stream has infinitely many wins. This file supplies an actual independent
fair-coin product measure and proves the missing almost-sure fairness fact.
It also proves that this policy is NOT pathwise fair: the all-false stream
activates one robot forever. Consequently the probability-zero termination
theorem below is not silently exported as a refutation against a contract that
requires a policy to be fair on every outcome. That source/adversary gate remains.

This does not prove the three-robot lower bound: its computation-to-distinct-
tower extraction and a bridge from source randomized programs remain open. The
generated randomized ring model still uses deterministic `compute`; changing
an axis label does not provide the probability semantics established here.
-/

namespace MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MobilityMatters.Theorems.RingProbabilisticTime

/-- A coin stream: one Boolean outcome for each activation number `t : ℕ`, where `true` is a win and `false` is a loss. It is the outcome space on which `fairCoins : Measure CoinStream` lives, with `ℕ` indexing the independent coins, and the input to `phase` and `trapComputation`. -/
abbrev CoinStream := ℕ → Bool

/-- One unbiased coin, including its actual probability measure. -/
noncomputable def fairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

instance fairCoin_probability : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

/-- Independent fresh coins indexed by activation number. The policy chooses
the actor before looking at this activation's coin. -/
noncomputable def fairCoins : Measure CoinStream :=
  Measure.infinitePi (fun _ : ℕ => fairCoin)

instance fairCoins_probability : IsProbabilityMeasure fairCoins := by
  unfold fairCoins
  infer_instance

/-- The measure `fairCoin` assigns mass `(1 / 2 : ℝ≥0∞)` to the singleton `{true}`. Thus a single unbiased coin is won with probability `1 / 2`; no hypothesis is needed. -/
@[simp] theorem fairCoin_true : fairCoin {true} = (1 / 2 : ℝ≥0∞) := by
  unfold fairCoin
  rw [bernoulliMeasure_apply _ (measurableSet_singleton true)]
  change ((1 / 2 : NNReal) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞)
  norm_num

/-- The event that the coin of activation `t` is won. -/
def winEvent (t : ℕ) : Set CoinStream := {coin | coin t = true}

/-- For each activation `t : ℕ`, the set `winEvent t = {coin : CoinStream | coin t = true}` is measurable, as a preimage of the measurable singleton `{true}` under evaluation at `t`; no hypothesis is needed beyond `t`. -/
theorem winEvent_measurable (t : ℕ) : MeasurableSet (winEvent t) := by
  exact (measurableSet_singleton true).preimage (measurable_pi_apply t)

/-- For each activation `t : ℕ`, the product measure `fairCoins` assigns `winEvent t` mass `(1 / 2 : ℝ≥0∞)`. Evaluation at `t` preserves the single-coin measure `fairCoin`, so this transports `fairCoin_true` along that evaluation. -/
@[simp] theorem winEvent_probability (t : ℕ) :
    fairCoins (winEvent t) = (1 / 2 : ℝ≥0∞) := by
  have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => fairCoin) t
  have hm := hp.measure_preimage (measurableSet_singleton true).nullMeasurableSet
  simpa only [winEvent, fairCoins, Set.preimage, Set.mem_singleton_iff, fairCoin_true] using hm

/-- Independence is proved from the product measure, not postulated as a
property of the policy's already chosen activations. -/
theorem independent_winEvents : iIndepSet winEvent fairCoins := by
  have h : iIndepFun (fun t : ℕ => fun coin : CoinStream => coin t) fairCoins := by
    exact iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin)
      (X := fun _ : ℕ => fun b : Bool => b) (fun _ => measurable_id)
  apply (iIndepSet_iff_meas_biInter winEvent_measurable).mpr
  intro s
  simpa only [winEvent, Set.preimage, Set.mem_singleton_iff] using
    h.measure_inter_preimage_eq_mul s (sets := fun _ => ({true} : Set Bool))
      (fun _ _ => measurableSet_singleton true)

/-- Independent unbiased coins have infinitely many wins almost surely. -/
theorem ae_infinite_wins :
    ∀ᵐ coin ∂fairCoins, ∀ T, ∃ t ≥ T, coin t = true := by
  have hsum : (∑' t : ℕ, fairCoins (winEvent t)) = ∞ := by
    simp only [winEvent_probability]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  have hone := measure_limsup_eq_one winEvent_measurable independent_winEvents hsum
  have hae : ∀ᵐ coin ∂fairCoins, coin ∈ limsup winEvent atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup winEvent_measurable)).mpr hone
  filter_upwards [hae] with coin hcoin
  simpa only [mem_limsup_iff_frequently_mem, frequently_atTop,
    winEvent, Set.mem_ofPred_eq] using hcoin

/-- The next selected robot depends on previous outcomes only. -/
theorem phase_prefix_congr (coin other : CoinStream) (t : ℕ)
    (h : ∀ s < t, coin s = other s) : phase coin t = phase other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [phase_succ, phase_succ, h t (by omega), ih (fun s hs => h s (by omega))]

/-- The actual adaptive trap policy is fair with probability one. This is
weaker than being a policy that is fair on every coin stream. -/
theorem trap_fair_ae (L : ℕ) (hL : 2 ≤ L) :
    ∀ᵐ coin ∂fairCoins, (trapComputation L coin).Fair := by
  filter_upwards [ae_infinite_wins] with coin hcoin
  exact trapComputation_fair L hL coin hcoin

/-- For each activation `t : ℕ`, the function `fun coin : CoinStream => phase coin t` is measurable. At `t = 0` it is constant; at `t + 1` it branches on the measurable event `winEvent t`, applying `prevIdx` to the measurable previous phase on a win and keeping it otherwise. -/
@[fun_prop] theorem phase_measurable (t : ℕ) : Measurable (fun coin : CoinStream => phase coin t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hp : Measurable (prevIdx : Fin 4 → Fin 4) := measurable_of_countable _
    exact (hp.comp ih).ite (winEvent_measurable t) ih

/-- Fairness is a measurable property of the actual chosen actors. -/
theorem trap_fair_measurable (L : ℕ) :
    MeasurableSet {coin : CoinStream | (trapComputation L coin).Fair} := by
  simp only [Computation.Fair, trapComputation]
  measurability

/-- Under this actual coin measure the trap reaches a terminal configuration
with probability zero. No fairness hypothesis is smuggled into this event. -/
theorem trap_terminal_probability_zero (L : ℕ) (hL : 2 ≤ L) :
    fairCoins {coin : CoinStream | ∃ t, Terminal ((trapComputation L coin).conf t).g} = 0 := by
  have hempty : {coin : CoinStream | ∃ t, Terminal ((trapComputation L coin).conf t).g} = ∅ := by
    ext coin
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    exact not_terminal L hL coin
  rw [hempty, measure_empty]

/-- The probability-one event consists of fair nonterminating computations.
This is the precise probabilistic conclusion; the pathwise policy restriction
is a separate source contract. -/
theorem trap_fair_nonterminating_probability_one (L : ℕ) (hL : 2 ≤ L) :
    fairCoins {coin : CoinStream | (trapComputation L coin).Fair ∧
      ¬ TerminatingExploration (trapComputation L coin)} = 1 := by
  have heq : {coin : CoinStream | (trapComputation L coin).Fair ∧
      ¬ TerminatingExploration (trapComputation L coin)} =
      {coin : CoinStream | (trapComputation L coin).Fair} := by
    ext coin
    simp only [Set.mem_ofPred_eq, never_terminates L hL coin, not_false_eq_true, and_true]
  rw [heq]
  exact (mem_ae_iff_prob_eq_one (trap_fair_measurable L)).mp (trap_fair_ae L hL)

/-- The all-losing stream keeps the selected actor at robot zero. -/
theorem losing_phase (t : ℕ) : phase (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [phase_succ, Bool.false_eq_true, ite_false] using ih

/-- This policy is not admissible under a pathwise fairness requirement.
An individual fair infinite path would not repair this failure. -/
theorem trap_not_pathwise_fair (L : ℕ) :
    ¬ ∀ coin : CoinStream, (trapComputation L coin).Fair := by
  intro h
  obtain ⟨t, _ht, hi⟩ := h (fun _ => false) (1 : Fin 4) 0
  change phase (fun _ => false) t = 1 at hi
  rw [losing_phase] at hi
  exact (by decide : (0 : Fin 4) ≠ 1) hi

end MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract
