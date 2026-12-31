module

public import MobilityMatters.Survey.Dispersion.GridMemoryLower
public import MobilityMatters.Survey.Dispersion.GridMemorySolver
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.Dispersion.Grid

@[expose] public section

/-!
# Square-grid dispersion: counted-state memory lower bound

The global deterministic relaxation gives each rule the common world, indexed
configuration and clock, but not its own robot index or separately readable own
identifier. IDs enter through counted initial state; compressed-ID candidates
are allowed and fail by twins, rather than being excluded by admission. A global
coordinate-route solver works on all square starts, ports and label permutations.

The paper engine embeds with identical states/entries and equal memory. The
separate recoverable-ID accounting theorem is independent of cross-write
semantics, which that engine does not formalize in full. These are not endpoints
over the generated model_grid with its uncounted private identifier input.
-/
namespace MobilityMatters.Survey.Dispersion.GridMemory

open MobilityMatters.Formalization
open MobilityMatters.Graphs
attribute [local instance] squareLocallyFinite

/-- Only memory is a meaningful resource of this model. Other resource fields
are interface placeholders, not source upper bounds. Valid worlds and all
candidate algorithms are admitted, including unsuccessful compressed-ID rules. -/
noncomputable def memoryModel (asm : Assumptions) : Model where
  assumptions := asm
  World := World
  Algo := Algorithm
  goal := Solves
  Solves := Solves
  admits _ _ := True
  team w := w.k
  size w := w.s * w.s
  edges w := 2 * w.s * (w.s - 1)
  degree w := min 4 (2 * (w.s - 1))
  agents _ := 0
  colours _ := 1
  bits := bits
  time _ _ := 0

/-- Actual admitted hard worlds grow in team size as well as node count.
The exact pointwise theorem has constant one and a ceiling logarithm. -/
theorem admitted_unbounded_team_memory (asm : Assumptions) (A : Algorithm)
    (hsolve : ∀ w, (memoryModel asm).admits A w → (memoryModel asm).Solves A w)
    (N : ℕ) :
    ∃ w, (memoryModel asm).admits A w ∧ N ≤ (memoryModel asm).size w ∧
      N ≤ (memoryModel asm).team w ∧
      Nat.clog 2 w.k ≤ (memoryModel asm).bits A w := by
  obtain ⟨w, hs, hk, hroot, hbound⟩ := exact_team_hard_world (max N 2) (by omega)
  have hstates := (hbound A (hsolve w trivial).2).2
  have hsize : N ≤ w.s * w.s := by
    rw [hs]
    have hN := le_max_left N 2
    have htwo := le_max_right N 2
    nlinarith
  refine ⟨w, trivial, hsize, ?_, ?_⟩
  · change N ≤ w.k
    rw [hk]
    exact le_max_left _ _
  · change Nat.clog 2 w.k ≤ bits A w
    rw [hk]
    exact hstates

/-- Exact source MEMORY row over the nonvacuous stronger-capability model.
The generated free-ID assembler is not equated with this model. -/
theorem obligation_lb_Kshemkalyani2020Grids_grid_1_sourceMemory :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_1
      (memoryModel Claims.dispersion.assumptions_grid) rfl := by
  intro A hsolve
  refine ⟨1, by decide, ?_⟩
  intro N
  obtain ⟨w, hadm, _, hteam, hbound⟩ :=
    admitted_unbounded_team_memory Claims.dispersion.assumptions_grid A
      (fun w hw => hsolve w hw trivial) (2 ^ N)
  refine ⟨w, hadm, trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 w.k
    change 2 ^ N ≤ w.k at hteam
    exact (Nat.le_log2 (by have := Nat.one_le_two_pow (n := N); omega)).2 hteam
  have hlog : Nat.log2 w.k ≤ Nat.clog 2 w.k := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_clog 2 w.k
  change Nat.log2 w.k ≤ 1 * bits A w + 1
  rw [one_mul]
  exact Nat.le_add_right_of_le (hlog.trans hbound)

/-- The universal solver is a single side/team-indexed rule, uniform over
ports, arbitrary placements and label permutations. -/
theorem memoryModel_nonvacuous (asm : Assumptions) :
    ∃ A, ∀ w, (memoryModel asm).admits A w ∧ (memoryModel asm).Solves A w :=
  ⟨solver, fun w => ⟨trivial, solver_solves w⟩⟩

/-- Zero-bit candidates are legal and admitted on every instance; admission
has not baked in the lower bound. This makes no success assertion at a hard start. -/
theorem memoryModel_below_bound (asm : Assumptions) (w : World) (B : ℕ) (hB : 0 < B) :
    ∃ A, (memoryModel asm).admits A w ∧ Legal A w ∧ (memoryModel asm).bits A w < B := by
  refine ⟨idle1state, trivial, idle1state_legal w, ?_⟩
  change bits idle1state w < B
  rw [idle1state_bits]
  exact hB

#print axioms bits_lower_of_reaches
#print axioms bits_of_recoverable_identifiers
#print axioms PaperFamily.run_eq
#print axioms PaperFamily.bits_eq
#print axioms solver_solves
#print axioms admitted_unbounded_team_memory
#print axioms obligation_lb_Kshemkalyani2020Grids_grid_1_sourceMemory
#print axioms memoryModel_nonvacuous
#print axioms memoryModel_below_bound
end MobilityMatters.Survey.Dispersion.GridMemory
