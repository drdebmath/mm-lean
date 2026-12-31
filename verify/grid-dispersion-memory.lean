import MobilityMatters.Survey.Dispersion.GridMemoryBridge

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.GridMemory

example : Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_1
    (memoryModel Claims.dispersion.assumptions_grid) rfl :=
  obligation_lb_Kshemkalyani2020Grids_grid_1_sourceMemory

example (asm : Assumptions) :
    ∃ A, ∀ w, (memoryModel asm).admits A w ∧ (memoryModel asm).Solves A w :=
  memoryModel_nonvacuous asm

#print axioms bits_lower_of_reaches
#print axioms bits_of_recoverable_identifiers
#print axioms PaperFamily.run_eq
#print axioms PaperFamily.solves_iff
#print axioms PaperFamily.bits_eq
#print axioms solver_permanent_tail
#print axioms solver_solves
#print axioms admitted_unbounded_team_memory
#print axioms obligation_lb_Kshemkalyani2020Grids_grid_1_sourceMemory
#print axioms memoryModel_nonvacuous
#print axioms memoryModel_below_bound
