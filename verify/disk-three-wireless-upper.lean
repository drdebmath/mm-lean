import MobilityMatters.Survey.EvacuationDiskThreeWireless.Assembled

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationDisk

example : Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_wireless_0
    model_disk_three_wireless rfl := ThreeWireless.source_upper

example : Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_wireless_0
    MobilityMatters.Survey.Evacuation.Models.model_disk_three_wireless
    MobilityMatters.Survey.Evacuation.Models.model_disk_three_wireless_assumptions :=
  ThreeWireless.Assembled.source_upper

example : ThreeWireless.bound < (422 : ℝ) / 100 := ThreeWireless.bound_lt_422_div_100

#print axioms ThreeWireless.bound_lt_422_div_100
#print axioms ThreeWireless.path_discovery
#print axioms ThreeWireless.budget
#print axioms ThreeWireless.path_physical
#print axioms ThreeWireless.path_wireless
#print axioms ThreeWireless.path_permanent
#print axioms ThreeWireless.source_upper
#print axioms ThreeWireless.Assembled.native_admissible
#print axioms ThreeWireless.Assembled.solver_solves
#print axioms ThreeWireless.Assembled.source_upper
#print axioms ThreeWireless.Assembled.solver_cost_lt
#print axioms ThreeWireless.Assembled.uniform_solver
#print axioms ThreeWireless.Assembled.nonvacuous
