import MobilityMatters.Survey.Dispersion.GridTimeBridge

-- Focused export and axiom audit. Run with one Lean worker.
open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.GridTime

example : Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_0
    (trajectoryModel Claims.dispersion.assumptions_grid) rfl :=
  obligation_lb_Kshemkalyani2020Grids_grid_0_sourceMovement

example (asm : Assumptions) : ∃ τ, ∀ w, (trajectoryModel asm).Solves τ w :=
  trajectoryModel_nonvacuous asm

#print axioms MobilityMatters.GridDispersionTime.sqrt_le_two_mul_time
#print axioms obligation_lb_Kshemkalyani2020Grids_grid_0_sourceMovement
#print axioms admitted_unbounded_team_lower_bound
#print axioms trajectoryModel_nonvacuous
#print axioms target_start_zero_time
#print axioms paper_run_grid_step
#print axioms paper_grid_deadline_lower_bound
