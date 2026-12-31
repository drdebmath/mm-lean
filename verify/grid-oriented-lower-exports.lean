import MobilityMatters.Survey.Dispersion.GridOrientedLowerExports

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion
open GridOrientedExport

example : Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_oriented_0
    (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented) rfl := orientedtime
example : Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_oriented_1
    (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented) rfl := orientedmemory

#print axioms orientedtime
#print axioms orientedmemory
#print axioms orientedtime_nonvacuous
#print axioms orientedmemory_nonvacuous
#print axioms orientedtime_below_bound
#print axioms orientedmemory_below_bound
#print axioms orientedtime_admitted_growing_team
#print axioms orientedmemory_admitted_growing_team
