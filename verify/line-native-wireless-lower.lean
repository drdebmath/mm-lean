import MobilityMatters.Survey.EvacuationLineNative.WirelessLower

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationLine

example : RNeeds MobilityMatters.Survey.Evacuation.Models.model_line_wireless 3 :=
  Native.WirelessLower.native_real_lower

example : Claims.evacuation.obligation_lb_Czyzowicz2021GroupEvacuation_line_wireless_0
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless_assumptions :=
  Native.WirelessLower.sourceCzyzowicz2021GroupEvacuation_line_wireless_0

example : Claims.evacuation.obligation_lb_Bampas2019Speeds_line_wireless_1
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless_assumptions :=
  Native.WirelessLower.sourceBampas2019Speeds_line_wireless_1

example : Claims.evacuation.obligation_optimal_time_line_wireless
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless
    MobilityMatters.Survey.Evacuation.Models.model_line_wireless_assumptions :=
  Native.WirelessLower.sourceOptimal_time_line_wireless

example (k : ℕ) (hk : 2 ≤ k) :
    RClaim MobilityMatters.Survey.Evacuation.Models.model_line_wireless
      (Bound.exact k) Bound.finite Bound.finite (RBound.exact 3) ∧
      RNeeds MobilityMatters.Survey.Evacuation.Models.model_line_wireless 3 :=
  Native.WirelessLower.nativeModelLineWirelessOptimal3 k hk

#print axioms TwoRunLower.ratio_ge_three
#print axioms Native.WirelessLower.raw_sameShape
#print axioms Native.WirelessLower.raw_radius_fixed
#print axioms Native.WirelessLower.actual_pre_discovery_agreement
#print axioms Native.WirelessLower.singleton_arrivals
#print axioms Native.WirelessLower.solver_ratio_ge_three
#print axioms Native.WirelessLower.native_cost
#print axioms Native.WirelessLower.native_lower_attained_admitted
#print axioms Native.WirelessLower.native_real_lower
#print axioms Native.WirelessLower.nativeModelLineWirelessOptimal3
#print axioms Native.WirelessLower.sourceOptimal_time_line_wireless
#print axioms Native.WirelessLower.smaller_admissible
#print axioms Native.WirelessLower.smaller_cost_admitted
#print axioms Native.WirelessLower.smaller_not_uniformly_solves
#print axioms Native.WirelessLower.native_nonvacuous
