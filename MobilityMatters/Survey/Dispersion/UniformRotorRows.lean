module

public import MobilityMatters.Survey.Dispersion.UniformRotorSolver
public import MobilityMatters.Survey.Dispersion.RingTimeLowerGlobal
public import MobilityMatters.Survey.Dispersion.AsyncTimeLower
public import MobilityMatters.Survey.Dispersion.GridOrientedTimeLower
public import MobilityMatters.Survey.Dispersion.UniformRotorGlobalSolver
public import MobilityMatters.Formalization.Bound.Dispersion.Global

@[expose] public section

/-!
# The time lower bounds of dispersion over the generated models, with their non-vacuity

Each theorem below is the generated obligation of a time lower bound (`NeedsOmegaTimeT` over
`model_<variant>`, the team from the instance), discharged by the lower-bound files, **together
with its non-vacuity witness in the same model**: the uniform program
`UniformRotor.rotorProgram` (one program for every team) meets the goal on every admitted
instance (`UniformRotorSolver.solver_<variant>`).  So the hypothesis of `NeedsOmegaTimeT` --
a program that disperses every admitted instance -- is satisfiable, and the bound is not
vacuous.  (6 Nov 2026.)

Row `global_0` (8 Dec 2026, hub task 1648): `model_global` runs on the global view (hub task 362),
which the rotor program does not read; its witness is the global-view program
`UniformRotorGlobal.globalRotor` (`solver_global`, proved in `UniformRotorGlobalSolver.lean` under
this namespace; the row is below, **over the global synchronous run**:
every admitted run of `model_global` is a `UniformRotorGlobal.GRun`, `toGRun`, whose samples at the
starts of the macro-steps form a `RotorRun`, `GRun.toRotor`).

| Source | Lean | Status |
|---|---|---|
| [Kshemkalyani2022GlobalJ] §2 p. 4, Thm 2.1 (`Ω(k)` rounds, global communication) | `obligation_lb_Kshemkalyani2022GlobalJ_global_0_nonvacuous`, `obligation_lb_Kshemkalyani2022GlobalJ_global_0_at_model` | PROVED over the global run (lower bound `RingTimeLowerGlobal`, witness `solver_global`) |
| a global-view solver of `model_global` | `solver_global` (in `UniformRotorGlobalSolver.lean`) | PROVED from `GRun.prephase`, `GRun.macroStep`, `GRun.reg_le` (subtasks 3103-3105) |
-/



namespace MobilityMatters.Survey.Dispersion.UniformRotorRows

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.UniformRotorSolver

/-- Row `base_0` (`Ω(k)` rounds), with its non-vacuity witness. -/
theorem obligation_lb_Kshemkalyani2019Efficient_base_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_base_0 model_base
        model_base_assumptions ∧
      ∃ u : model_base.Algo, ∀ w, model_base.admits u w → model_base.Solves u w :=
  ⟨RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_base_0_generated, solver_base⟩

/-- Row `rooted_0` (`Ω(k)` rounds), with its non-vacuity witness. -/
theorem obligation_lb_Kshemkalyani2019Efficient_rooted_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_rooted_0 model_rooted
        model_rooted_assumptions ∧
      ∃ u : model_rooted.Algo, ∀ w, model_rooted.admits u w → model_rooted.Solves u w :=
  ⟨RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_rooted_0_generated, solver_rooted⟩

/-- Row `ring_0` (`Ω(k)` rounds), with its non-vacuity witness. -/
theorem obligation_lb_Kshemkalyani2019Efficient_ring_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_ring_0 model_ring
        model_ring_assumptions ∧
      ∃ u : model_ring.Algo, ∀ w, model_ring.admits u w → model_ring.Solves u w :=
  ⟨RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_ring_0_generated, solver_ring⟩

/-- Row `async_0` (`Ω(k)` rounds), with its non-vacuity witness: the program meets the goal
under every fair schedule. -/
theorem obligation_lb_Kshemkalyani2019Efficient_async_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_async_0 model_async
        model_async_assumptions ∧
      ∃ u : model_async.Algo, ∀ w, model_async.admits u w → model_async.Solves u w :=
  ⟨AsyncTimeLower.obligation_lb_Kshemkalyani2019Efficient_async_0_generated, solver_async⟩

/-- Row `global_0` (`Ω(k)` rounds), with its non-vacuity witness, **over the global run**: the
lower bound is re-proved over the global step (`RingTimeLowerGlobal`, hub task 1526) and the witness
is the global-view program (`solver_global`, hub task 1648).  (Withdrawn 26 Nov 2026 by hub task
362, restored 8 Dec 2026.) -/
theorem obligation_lb_Kshemkalyani2022GlobalJ_global_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2022GlobalJ_global_0 model_global
        model_global_assumptions ∧
      ∃ u : model_global.Algo, ∀ w, model_global.admits u w → model_global.Solves u w :=
  ⟨RingTimeLowerGlobal.obligation_lb_Kshemkalyani2022GlobalJ_global_0_generated, solver_global⟩

/-- Row `global_0` as the bound statement of the model. -/
theorem obligation_lb_Kshemkalyani2022GlobalJ_global_0_at_model :
    Claims.dispersion.obligation_lb_Kshemkalyani2022GlobalJ_global_0_at_model :=
  obligation_lb_Kshemkalyani2022GlobalJ_global_0_nonvacuous.1

/- Row `dynamic_global_0` (`Ω(k)` rounds): since 11 Nov 2026 `model_dynamic_global` runs on
dynamic graphs and the rotor program is no longer a solver of it; the row's non-vacuity witness is
the shifting program: `DynGlobalRows.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_nonvacuous`. -/

/-- Row `grid_0` (`Ω(√k)` rounds), with its non-vacuity witness. -/
theorem obligation_lb_Kshemkalyani2020Grids_grid_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_0 model_grid
        model_grid_assumptions ∧
      ∃ u : model_grid.Algo, ∀ w, model_grid.admits u w → model_grid.Solves u w :=
  ⟨GridTimeLower.obligation_lb_Kshemkalyani2020Grids_grid_0_generated, solver_grid⟩

/-- Row `grid_oriented_0` (`Ω(√k)` rounds), with its non-vacuity witness. -/
theorem obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_oriented_0 model_grid_oriented
        model_grid_oriented_assumptions ∧
      ∃ u : model_grid_oriented.Algo,
        ∀ w, model_grid_oriented.admits u w → model_grid_oriented.Solves u w :=
  ⟨GridOrientedTimeLower.obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_generated,
    solver_grid_oriented⟩

#print axioms obligation_lb_Kshemkalyani2019Efficient_base_0_nonvacuous
#print axioms obligation_lb_Kshemkalyani2019Efficient_rooted_0_nonvacuous
#print axioms obligation_lb_Kshemkalyani2019Efficient_ring_0_nonvacuous
#print axioms obligation_lb_Kshemkalyani2019Efficient_async_0_nonvacuous
#print axioms solver_global
#print axioms obligation_lb_Kshemkalyani2022GlobalJ_global_0_nonvacuous
#print axioms obligation_lb_Kshemkalyani2022GlobalJ_global_0_at_model
#print axioms obligation_lb_Kshemkalyani2020Grids_grid_0_nonvacuous
#print axioms obligation_lb_Kshemkalyani2020Grids_grid_oriented_0_nonvacuous

end MobilityMatters.Survey.Dispersion.UniformRotorRows
