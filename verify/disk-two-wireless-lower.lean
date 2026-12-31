import MobilityMatters.Survey.EvacuationDiskWirelessLower.Assembled
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Formalization
#print axioms Assembled.source_lower
#print axioms Assembled.source_optimal
#print axioms lower_bound
example : Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_two_wireless_0
    MobilityMatters.Survey.Evacuation.Models.model_disk_two_wireless
    MobilityMatters.Survey.Evacuation.Models.model_disk_two_wireless_assumptions :=
  Assembled.source_lower
example : Claims.evacuation.obligation_optimal_time_disk_two_wireless
    MobilityMatters.Survey.Evacuation.Models.model_disk_two_wireless
    MobilityMatters.Survey.Evacuation.Models.model_disk_two_wireless_assumptions :=
  Assembled.source_optimal
