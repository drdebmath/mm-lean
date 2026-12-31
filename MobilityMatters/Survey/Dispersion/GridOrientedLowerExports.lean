module

public import MobilityMatters.Survey.Dispersion.GridTimeBridge
public import MobilityMatters.Survey.Dispersion.GridMemoryBridge
public import MobilityMatters.Formalization.Claims.Dispersion.GridOriented

@[expose] public section

/-!
# Oriented square-grid lower-bound exports

Wrappers only: the movement and counted-state arguments are reused from the
library with `Claims.dispersion.assumptions_grid_oriented`. These are endpoints
in the stronger-capability models, not equalities with a generated assembler.

Both relaxations already grant global geometry and coordinates. Consistent
N/E/S/W knowledge is therefore available, not a restriction to unoriented
protocols. The time model permits arbitrary instance-dependent trajectories;
the deterministic memory rule sees common world/configuration/clock data but
has no separately supplied own index or uncounted private identifier. Labels
enter through counted initial state; compressed-ID candidates remain admitted.
The unused resource fields do not assert source upper bounds.

`GridMemory.bits_of_recoverable_identifiers` remains a separate source
counted-ID accounting fact: a decoder from counted initial states already
forces enough states, independently of behavior or cross-writes. The paper
engine projection does not formalize full source cross-write semantics, so
these exports do not silently extend its behavioral simulation to that model.
No new independence, ownership, or result-ID claim is made here.
-/

namespace MobilityMatters.Survey.Dispersion.GridOrientedExport

open MobilityMatters.Formalization

/-- A named, single trajectory solves every admitted oriented instance. -/
theorem orientedtime_universal_solver :
    ∀ w, (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).admits
        GridTime.coordinateTrajectory w ∧
      (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).Solves
        GridTime.coordinateTrajectory w :=
  fun w => ⟨trivial, GridTime.coordinateTrajectory_solves w⟩

/-- Explicit nonvacuity, with admission as well as universal success. -/
theorem orientedtime_nonvacuous :
    ∃ τ, ∀ w,
      (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).admits τ w ∧
      (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).Solves τ w :=
  ⟨GridTime.coordinateTrajectory, orientedtime_universal_solver⟩

/-- The same counted-state solver works on every start, port labelling and
label permutation; no per-world choice of algorithm is made. -/
theorem orientedmemory_universal_solver :
    ∀ w, (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).admits
        GridMemory.solver w ∧
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).Solves
        GridMemory.solver w :=
  fun w => ⟨trivial, GridMemory.solver_solves w⟩

/-- Explicit nonvacuity for the counted-state memory relaxation. -/
theorem orientedmemory_nonvacuous :
    ∃ A, ∀ w,
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).admits A w ∧
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).Solves A w :=
  ⟨GridMemory.solver, orientedmemory_universal_solver⟩

/-- Hard time witnesses are admitted and grow in both nodes and team size. -/
theorem orientedtime_admitted_growing_team (τ : GridTime.Trajectory)
    (hsolve : ∀ w,
      (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).admits τ w →
      (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).Solves τ w)
    (N : ℕ) :
    ∃ w,
      (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).admits τ w ∧
      N ≤ (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).size w ∧
      N ≤ (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).team w ∧
      Nat.sqrt ((GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).team w) ≤
        2 * (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).time τ w :=
  GridTime.admitted_unbounded_team_lower_bound
    Claims.dispersion.assumptions_grid_oriented τ hsolve N

/-- Hard memory witnesses retain the sharp ceiling-logarithm bound. -/
theorem orientedmemory_admitted_growing_team (A : GridMemory.Algorithm)
    (hsolve : ∀ w,
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).admits A w →
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).Solves A w)
    (N : ℕ) :
    ∃ w,
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).admits A w ∧
      N ≤ (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).size w ∧
      N ≤ (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).team w ∧
      Nat.clog 2 w.k ≤
        (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).bits A w :=
  GridMemory.admitted_unbounded_team_memory
    Claims.dispersion.assumptions_grid_oriented A hsolve N

/-- The exact oriented survey TIME obligation, with constant two. -/
theorem orientedtime :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_oriented_0
      (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented) rfl := by
  intro τ hsolve
  refine ⟨2, by decide, ?_⟩
  intro N
  obtain ⟨w, hadm, _, hteam, hbound⟩ :=
    orientedtime_admitted_growing_team τ (fun w hw => hsolve w hw trivial) (N * N)
  exact ⟨w, hadm, trivial, Nat.le_sqrt.2 hteam, Or.inr (Nat.le_add_right_of_le hbound)⟩

/-- The exact oriented survey MEMORY obligation, with constant one. -/
theorem orientedmemory :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_oriented_1
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented) rfl := by
  intro A hsolve
  refine ⟨1, by decide, ?_⟩
  intro N
  obtain ⟨w, hadm, _, hteam, hbound⟩ :=
    orientedmemory_admitted_growing_team A (fun w hw => hsolve w hw trivial) (2 ^ N)
  refine ⟨w, hadm, trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 w.k
    change 2 ^ N ≤ w.k at hteam
    exact (Nat.le_log2 (by have := Nat.one_le_two_pow (n := N); omega)).2 hteam
  have hlog : Nat.log2 w.k ≤ Nat.clog 2 w.k := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_clog 2 w.k
  change Nat.log2 w.k ≤ 1 * GridMemory.bits A w + 1
  rw [one_mul]
  exact Nat.le_add_right_of_le (hlog.trans hbound)

/-- Smaller-time legal candidates are present, not filtered out by the model. -/
theorem orientedtime_below_bound (w : GridTime.GridInst) (B : ℕ) (hB : 0 < B) :
    ∃ τ, τ.Legal w ∧
      (GridTime.trajectoryModel Claims.dispersion.assumptions_grid_oriented).time τ w < B :=
  GridTime.trajectoryModel_below_bound Claims.dispersion.assumptions_grid_oriented w B hB

/-- Smaller-memory legal candidates are admitted, not excluded by accounting. -/
theorem orientedmemory_below_bound (w : GridMemory.World) (B : ℕ) (hB : 0 < B) :
    ∃ A,
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).admits A w ∧
      GridMemory.Legal A w ∧
      (GridMemory.memoryModel Claims.dispersion.assumptions_grid_oriented).bits A w < B :=
  GridMemory.memoryModel_below_bound Claims.dispersion.assumptions_grid_oriented w B hB

#print axioms orientedtime
#print axioms orientedmemory
#print axioms orientedtime_nonvacuous
#print axioms orientedmemory_nonvacuous
#print axioms orientedtime_admitted_growing_team
#print axioms orientedmemory_admitted_growing_team
end MobilityMatters.Survey.Dispersion.GridOrientedExport
