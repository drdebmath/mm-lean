module

public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsAsyncOneAxis
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Solver

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC non-rigid one axis: [Poudel2021FaultTolerant] Theorem 1.1, Lemma 5.7: three colours, O(N) epochs, N ≥ 3

Stub of hub task #922 (split).  Status: PROVED (28 Nov 2026; was CONDITIONAL on the subtask stub
`Solver.three_colour_solver_exists`, hub task #1722) until that subtask is proved.

The row `obligation_Poudel2021FaultTolerant_lights_async_one_axis_2` is `ClaimT
model_lights_async_one_axis (atLeast 3) (atMost 3) finite (bigO size)`.  It follows from one
uniform program and one constant `C` that, on every admitted instance with at least three robots,
use at most three colours, meet the goal, and finish within `C * size + C` epochs
(`Solver.three_colour_solver_exists`, the algorithmic content of [Poudel2021FaultTolerant]
Theorem 1.1 p. 118 and Lemma 5.7 p. 132 with f = 0, at most 2N + 1 epochs).  The team of the run
is the team of the instance (`model_lights_async_one_axis_teamAt`), so the covered instances are the
admitted ones with N ≥ 3; every uniform program admits every well-formed world
(`Compose.composeT_admits`), so the three-robot world `threeWorld` witnesses non-vacuity.  The
O(N) bound is read on `M.size`, which is the team on admitted worlds (injective starts).

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Thm 1.1 p. 118, Lemma 5.7 p. 132 (f = 0), the row at the model | `obligation_Poudel2021FaultTolerant_lights_async_one_axis_2_discharged` | PROVED (through `Solver.three_colour_solver_exists`, #1722) |
| a three-robot instance of the model (non-vacuity) | `threeWorld` | PROVED |
| the solver (algorithm and analysis, §§4-5) | `Solver.three_colour_solver_exists` | PROVED (subtask #1722, 28 Nov 2026) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant

open MobilityMatters.Formalization

/-- The start of three robots at `(0,0)`, `(1,0)` and `(2,0)`. -/
noncomputable def threeStart : MobilityMatters.Plane.Config 3 :=
  fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P)

/-- The three starting points are distinct. -/
theorem threeStart_injective : Function.Injective threeStart := by
  intro i j h
  have h0 := congrArg (fun p : MobilityMatters.Plane.P => p 0) h
  simp [threeStart] at h0
  exact Fin.ext (by exact_mod_cast h0)

/-- A well-formed world of the model with three robots (non-vacuity of the class `atLeast 3`). -/
noncomputable def threeWorld : (MobilityMatters.Assemble.Plane.Compose.compose
    MobilityMatters.Survey.MutualVisibility.Models.axes_lights_async_one_axis
    MobilityMatters.Survey.MutualVisibility.Models.goal_lights_async_one_axis
    MobilityMatters.Survey.MutualVisibility.Models.parts_lights_async_one_axis).World :=
  ⟨⟨3, ⟨threeStart, 0⟩⟩, ⟨(by decide : 2 ≤ 3), trivial, threeStart_injective⟩⟩

/-- [Poudel2021FaultTolerant] Theorem 1.1 p. 118, Lemma 5.7 p. 132 (f = 0): three colours and
O(N) epochs for N ≥ 3 robots in non-rigid ASYNC with a common directed axis. -/
theorem obligation_Poudel2021FaultTolerant_lights_async_one_axis_2_discharged :
    Claims.mutual_visibility.obligation_Poudel2021FaultTolerant_lights_async_one_axis_2_at_model := by
  obtain ⟨u, C, hu⟩ := Solver.three_colour_solver_exists
  refine ⟨u, C, ⟨threeWorld, ?_⟩, fun w hw => (hu w hw.1 hw.2).1, trivial,
    ⟨⟨C, fun w hw => (hu w hw.1 hw.2).2.2.2⟩, fun w hw => (hu w hw.1 hw.2).2.2.1⟩,
    fun w hw => (hu w hw.1 hw.2).2.1⟩
  exact ⟨MobilityMatters.Assemble.Plane.Compose.composeT_admits _ rfl u threeWorld, le_refl 3⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant
