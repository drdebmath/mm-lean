import MobilityMatters.Survey.EvacuationLineWirelessBridge

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationLine

example (k : ℕ) (hk : 2 ≤ k) :
    Claims.evacuation.obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0
      (model_line_wireless k) rfl := WirelessBridge.czyzowicz_lower hk

example : Claims.evacuation.obligation_lb_Bampas2019Speeds_line_wireless_1
    (model_line_wireless 2) rfl := WirelessBridge.bampas_lower_two

example (k : ℕ) (hk : 2 ≤ k) :
    Claims.evacuation.obligation_optimal_time_line_wireless
      (model_line_wireless k) rfl := WirelessBridge.wireless_optimal hk

#print axioms WirelessLower.pair_ratio_ge_three
#print axioms WirelessLower.pair_budget_ge_three
#print axioms WirelessLower.arbitrarily_far_counterexample
#print axioms WirelessLower.eventual_additive_factor_ge_three
#print axioms WirelessClonedUpper.cloned_all_at_deadline
#print axioms WirelessBridge.czyzowicz_lower
#print axioms WirelessBridge.bampas_lower_two
#print axioms WirelessBridge.wireless_optimal
#print axioms WirelessBridge.wireless_nonvacuous
