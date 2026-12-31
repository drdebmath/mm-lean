module

public import MobilityMatters.Formalization.Bound.MutualVisibility.FstaSsync
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.MutualVisibility.Rows.FstaSsync.Solver
public import MobilityMatters.Survey.MutualVisibility.Shared.TwostartInjective

@[expose] public section

/-!
# Mutual visibility, "Finite state, SSYNC, non-rigid": the outstanding rows (hub task #920)

Model `model_fsta_ssync` (contract: note of hub task #920, 28 Nov 2026; source audit #291).
Both rows are the proposition `ClaimT model_fsta_ssync finite (atMost 2) finite finite`.  They
follow from one uniform program with at most two internal states that solves the goal on every
admitted instance (`Solver.two_state_solver_exists`, subtask #1860): with the team class
`finite` the covered instances are the admitted ones, and every uniform program admits every
well-formed world (`Compose.composeT_admits`), so the two-robot world `twoWorld` witnesses
non-vacuity. The goal reads positional stopping (`StoppedFrom`). The proof uses the
deterministic one-state perpendicular-move program of #1860. [Bhagat2019Visibility] p. 6 uses
a randomized type-1 move and the paper uses explicit termination.

| source | row (bound statement `_at_model`) | Lean | status |
|---|---|---|---|
| [Bhagat2019Visibility] Theorem 1 (arXiv p. 9) | `obligation_Bhagat2019Visibility_fsta_ssync_0` | `obligation_Bhagat2019Visibility_fsta_ssync_0_discharged` | PROVED |
| survey optimality, upper half (2 states) | `obligation_optimal_colours_fsta_ssync_upper` | `obligation_optimal_colours_fsta_ssync_upper_discharged` | PROVED (same proposition as the result row) |
| a two-robot instance of the model (non-vacuity) | — | `twoWorld` | DEFINED |
| [DiLuna2017Mutual] sect. 7 p. 55 (one-state lower bound) | `obligation_lb_DiLuna2017Mutual_fsta_ssync_0` | — | NOT STATED (weak termination, hub task 291 C2, engine task #1405) |
| survey open question (ASYNC) | `open_fsta_ssync_mutual_visibility_0` | — | text only (a comment in the claims file) |
-/

namespace MobilityMatters.Survey.MutualVisibility.FstaSsyncRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- The start of two robots at `(0,0)` and `(1,0)`. -/
noncomputable def twoStart : MobilityMatters.Plane.Config 2 :=
  fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P)

/-- The two starting points are distinct. -/
theorem twoStart_injective : Function.Injective twoStart :=
  MobilityMatters.Survey.MutualVisibility.Shared.injective_of_eq_smul twoStart fun _ => rfl

/-- A well-formed world of the model with two robots (non-vacuity of the class `finite`). -/
noncomputable def twoWorld : (MobilityMatters.Assemble.Plane.Compose.compose
    axes_fsta_ssync goal_fsta_ssync parts_fsta_ssync).World :=
  ⟨⟨2, ⟨twoStart, 0⟩⟩, ⟨le_refl 2, trivial, twoStart_injective⟩⟩

/-- [Bhagat2019Visibility] Theorem 1: two internal states suffice for collision-free mutual
visibility in the generated non-rigid SSYNC model, using the deterministic solver of #1860. -/
theorem obligation_Bhagat2019Visibility_fsta_ssync_0_discharged :
    Claims.mutual_visibility.obligation_Bhagat2019Visibility_fsta_ssync_0_at_model := by
  obtain ⟨u, hu⟩ := FstaSsync.Solver.two_state_solver_exists
  refine ⟨u, 0, ⟨twoWorld, ?_⟩, fun w hw => (hu w hw.1).1, trivial, trivial,
    fun w hw => (hu w hw.1).2⟩
  exact ⟨MobilityMatters.Assemble.Plane.Compose.composeT_admits _ rfl u twoWorld, trivial⟩

/-- The upper half of the colour optimality: the proposition of the two-state row. -/
theorem obligation_optimal_colours_fsta_ssync_upper_discharged :
    Claims.mutual_visibility.obligation_optimal_colours_fsta_ssync_upper_at_model :=
  obligation_Bhagat2019Visibility_fsta_ssync_0_discharged

end MobilityMatters.Survey.MutualVisibility.FstaSsyncRemaining
