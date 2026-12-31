import MobilityMatters.Survey.EvacuationDiskTwoWireless.Assembled

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationDisk

example : Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_two_wireless_0
    model_disk_two_wireless rfl := TwoWireless.source_upper

example : Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_two_wireless_0
    MobilityMatters.Survey.Evacuation.Models.model_disk_two_wireless
    MobilityMatters.Survey.Evacuation.Models.model_disk_two_wireless_assumptions :=
  TwoWireless.Assembled.source_upper

#print axioms TwoWireless.path_discovery
#print axioms TwoWireless.path_not_found_before
#print axioms TwoWireless.dist_circlePoint_neg
#print axioms TwoWireless.angle_cost_isGreatest
#print axioms TwoWireless.path_physical
#print axioms TwoWireless.path_wireless
#print axioms TwoWireless.path_permanent
#print axioms TwoWireless.source_upper
#print axioms TwoWireless.Assembled.solver
#print axioms TwoWireless.Assembled.native_taskWithin
#print axioms TwoWireless.Assembled.solver_solves
#print axioms TwoWireless.Assembled.solver_cost
#print axioms TwoWireless.Assembled.source_upper
#print axioms TwoWireless.Assembled.uniform_solver
#print axioms TwoWireless.Assembled.nonvacuous
