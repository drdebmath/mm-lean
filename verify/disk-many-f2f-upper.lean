import MobilityMatters.Survey.EvacuationDiskSector.Assembled

open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationDisk

example (k : ℕ) (hk : 0 < k) :
    RClaim MobilityMatters.Survey.Evacuation.Models.model_disk_many_f2f
      (Bound.exact k) Bound.finite Bound.finite
      (RBound.atMost (3 + 2 * Real.pi / (k : ℝ))) :=
  Sector.Assembled.all_teams_upper k hk

example : Claims.evacuation.obligation_Czyzowicz2014Evacuating_disk_many_f2f_0
    MobilityMatters.Survey.Evacuation.Models.model_disk_many_f2f
    MobilityMatters.Survey.Evacuation.Models.model_disk_many_f2f_assumptions :=
  Sector.Assembled.source_upper

example : @Sector.path 3 = ThreeSector.path := Sector.path_three_eq

#print axioms Sector.sector_coverage
#print axioms Sector.path_discovery_window
#print axioms Sector.path_speedBounded
#print axioms Sector.path_mem_unitDisk
#print axioms Sector.path_three_eq
#print axioms Sector.Assembled.native_admissible
#print axioms Sector.Assembled.native_comm
#print axioms Sector.Assembled.native_taskWithin
#print axioms Sector.Assembled.native_permanent
#print axioms Sector.Assembled.solver_goal
#print axioms Sector.Assembled.solver_cost
#print axioms Sector.Assembled.all_teams_upper
#print axioms Sector.Assembled.source_upper
#print axioms Sector.Assembled.uniform_solver
#print axioms Sector.Assembled.nonvacuous
