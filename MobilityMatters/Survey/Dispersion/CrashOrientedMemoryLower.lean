module

public import MobilityMatters.Survey.Dispersion.Models.CrashGridOriented
public import MobilityMatters.Formalization.Claims.Dispersion.CrashGridOriented
public import MobilityMatters.Survey.Dispersion.CrashOrientedLabelSymmetry

@[expose] public section

/-!
# Counted memory lower bound for crash-grid-oriented

| Source | Declaration | Status |
| --- | --- | --- |
| Kshemkalyani2020Grids, Thm 1.2, PDF p.3; Augustine2018Tradeoffs, Thm 2, PDF p.6 | `obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_1` | PROVED on the exact generated counted model |

The memory obstruction transfers through admitted fault-free executions;
the source theorem is not a crash algorithm. Symmetry forces label access,
and the counted model charges `Nat.clog 2 team` for it. The anonymous-node
hypothesis `hnode` is discharged by its default `rfl` at these concrete axes.
The admitted square family has side and team `2^N`, so log-team is unbounded.
Label-blind one-state programs have smaller counted memory and are admitted,
but do not solve all instances.

Non-vacuity evidence (cited without importing another row's proof):
`MobilityMatters.Survey.Dispersion.CrashRotorSolver.solver_crash_grid_oriented`
in `CrashRotorSolver.lean` supplies an all-instance solver for this exact model.
The former conjunction with that solver is replaced by this citation to keep
the proof dependency closure small. Orientation is recorded but not
operationally read; this is a limitation of the engine, not a compass theorem.

The Ω(log k) bound comes from the counted model's identifier charge
`labelCharge`: any program that reads labels pays `Nat.clog 2 team` bits.
This is the paper's identifier counting convention, not a counting argument
over arbitrary encodings of identifiers.
The source theorem is fault-free; its obstruction transfers through the
admitted fault-free executions. This proof does not formalise Augustine's
pigeonhole argument over memory states. The oriented row is the same theorem:
orientation is recorded by the engine but never read operationally.
-/

namespace MobilityMatters.Survey.Dispersion.CrashOrientedMemoryLower

open MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry

theorem obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_1 :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_1
      MobilityMatters.Survey.Dispersion.Models.model_crash_grid_oriented rfl :=
  needsOmega_log MobilityMatters.Survey.Dispersion.Models.axes_crash_grid_oriented rfl rfl rfl
    rfl rfl



end MobilityMatters.Survey.Dispersion.CrashOrientedMemoryLower