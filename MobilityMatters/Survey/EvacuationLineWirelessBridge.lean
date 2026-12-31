module

public import MobilityMatters.Survey.EvacuationLineWirelessLower
public import MobilityMatters.Survey.EvacuationLineWirelessUpper

@[expose] public section

/-!
# Wireless line evacuation: source exports of the real ratio-three lower bound

One canonical lower-bound argument supplies two cited source records; exactness
is a consequence of that lower bound and the existing opposite-direction upper
witness, cloned to arbitrary teams of at least two. No rounded `Nat.ceil` bound
is used here. These are endpoints over `Survey.EvacuationLine.model_line_wireless`,
not the distinct generated `Survey.Evacuation.Models.model_line_wireless`.
-/
namespace MobilityMatters.Survey.EvacuationLine.WirelessBridge

open MobilityMatters.Formalization
open MobilityMatters.Search
open WirelessLower WirelessClonedUpper

/-- The real lower bound is attained by the constant claimed-cost measure.
This does not assert that every exit's realized evacuation ratio equals three. -/
theorem wireless_real_lower {k : ℕ} (hk : 0 < k) :
    RNeeds (model_line_wireless k) 3 := by
  apply RNeeds.of_attained
  intro alg hsol
  have hT : 3 ≤ alg.T := physical_line_ratio_ge_three hk alg.physical (fun w => hsol w trivial)
  refine ⟨⟨2, by norm_num [LineExit]⟩, ?_⟩
  exact hT

/-- The first-hit argument supports the source's arbitrary finite teams (`k≥2`). -/
theorem czyzowicz_lower {k : ℕ} (hk : 2 ≤ k) :
    Claims.evacuation.obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0
      (model_line_wireless k) rfl :=
  wireless_real_lower (by omega)

/-- The two-speed source's unit-speed specialization has exactly two robots.
It is an export of the same mathematical lower bound, not a second proof. -/
theorem bampas_lower_two :
    Claims.evacuation.obligation_lb_Bampas2019Speeds_line_wireless_1
      (model_line_wireless 2) rfl := by
  intro alg hsol w₀ hw₀ _ ε hε
  have hT : 3 ≤ alg.T :=
    physical_line_ratio_ge_three (by norm_num) alg.physical (fun w => hsol w trivial)
  exact ⟨w₀, hw₀, rfl, by show (3 : ℝ) - ε ≤ alg.T; linarith⟩

/-- Exact real ratio three for every team at least two: the upper witness is
reused, while optimality follows from the new lower bound. -/
theorem wireless_optimal {k : ℕ} (hk : 2 ≤ k) :
    Claims.evacuation.obligation_optimal_time_line_wireless
      (model_line_wireless k) rfl :=
  ⟨cloned_real_exact hk, wireless_real_lower (by omega)⟩

/-- All source-team parameters have a genuine uniform solver and admitted
smaller claimed costs, so the lower bound is not a model-shape vacuity. -/
theorem wireless_nonvacuous {k : ℕ} (hk : 2 ≤ k) :
    (∃ alg : (model_line_wireless k).Algo,
      ∀ w : (model_line_wireless k).World,
        (model_line_wireless k).admits alg w ∧ (model_line_wireless k).Solves alg w) ∧
    (∃ alg : (model_line_wireless k).Algo,
      ∃ w : (model_line_wireless k).World,
        (model_line_wireless k).admits alg w ∧ (model_line_wireless k).cost alg w < 3) :=
  ⟨cloned_uniform_solver hk, smaller_cost_admitted hk⟩

#print axioms WirelessLower.pair_ratio_ge_three
#print axioms WirelessLower.arbitrarily_far_counterexample
#print axioms wireless_real_lower
#print axioms czyzowicz_lower
#print axioms bampas_lower_two
#print axioms wireless_optimal
#print axioms wireless_nonvacuous
end MobilityMatters.Survey.EvacuationLine.WirelessBridge
