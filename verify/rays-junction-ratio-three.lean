import MobilityMatters.Survey.EvacuationRaysBridge
import MobilityMatters.Survey.EvacuationLineWirelessBridge

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationLine

example (m : ℕ) (hm : 2 ≤ m) :
    Claims.evacuation.obligation_Brandt2020Rays_rays_junction_0
      (model_rays_junction m) rfl := RaysBridge.brandt_upper m hm
example (m : ℕ) (hm : 2 ≤ m) :
    Claims.evacuation.obligation_lb_Brandt2020Rays_rays_junction_0
      (model_rays_junction m) rfl := RaysBridge.brandt_lower m hm
example (m : ℕ) (hm : 2 ≤ m) :
    Claims.evacuation.obligation_optimal_time_rays_junction
      (model_rays_junction m) rfl := RaysBridge.rays_optimal m hm

-- Existing line API survives the extraction.
example : Claims.evacuation.obligation_lb_Bampas2019Speeds_line_wireless_1
    (model_line_wireless 2) rfl := WirelessBridge.bampas_lower_two

#print axioms PairLower.pair_ratio_ge_three
#print axioms WirelessLower.pair_ratio_ge_three
#print axioms WirelessLower.eventual_additive_factor_ge_three
#print axioms RaysUpper.rays_physical
#print axioms RaysUpper.rays_all_at_three
#print axioms RaysBridge.brandt_upper
#print axioms RaysBridge.brandt_lower
#print axioms RaysBridge.rays_optimal
#print axioms RaysBridge.rays_nonvacuous
