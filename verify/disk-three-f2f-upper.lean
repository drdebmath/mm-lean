import MobilityMatters.Survey.EvacuationDiskThreeSector.Assembled

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationDisk

example : Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_f2f_0
    model_disk_three_f2f rfl := ThreeSector.source_upper

example : Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_three_f2f_0
    MobilityMatters.Survey.Evacuation.Models.model_disk_three_f2f
    MobilityMatters.Survey.Evacuation.Models.model_disk_three_f2f_assumptions :=
  ThreeSector.Assembled.source_upper

#print axioms ThreeSector.Assembled.native_commOk
#print axioms ThreeSector.Assembled.actual_exit
#print axioms ThreeSector.Assembled.native_admissible
#print axioms ThreeSector.Assembled.nativeSolves
#print axioms ThreeSector.Assembled.native_permanent
#print axioms ThreeSector.Assembled.solver_solves
#print axioms ThreeSector.Assembled.solver_goal
#print axioms ThreeSector.Assembled.solver_cost
#print axioms ThreeSector.Assembled.source_upper
#print axioms ThreeSector.Assembled.uniform_solver
#print axioms ThreeSector.Assembled.nonvacuous

#print axioms ThreeSector.sector_coverage
#print axioms ThreeSector.path_discovery_window
#print axioms ThreeSector.path_speedBounded
#print axioms ThreeSector.path_mem_unitDisk
#print axioms ThreeSector.path_physical
#print axioms ThreeSector.path_f2f
#print axioms ThreeSector.path_all_at_bound
#print axioms ThreeSector.path_permanent
#print axioms ThreeSector.source_upper
#print axioms ThreeSector.uniform_solver
