module

public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2021Constant.Solver

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid: [Sharma2021Constant] Theorem 1: 47 colours, O(1) epochs in ASYNC

Hub task #1702 (a piece of #921).  Status: PROVED, **by our own program, not by the printed
47-colour algorithm** of [Sharma2021Constant].

The row `obligation_Sharma2021Constant_lights_async_time_3` is `ClaimT model_lights_async_time
finite (atMost 47) finite (bigO (fun w => 1))`.  It follows from one uniform program and one
constant `C` that use at most 47 colours, have bounded time at most `C` epochs and solve the goal
on every admitted instance (`Solver.constant_solver_exists`, hub task #1738).  With the team class
`finite` the covered instances are the admitted ones, and every uniform program admits every
well-formed world (`uniform_admits`), so the two-robot world `twoWorld` witnesses non-vacuity.  The
time bound is the solver's own epoch count (`Parts.events.timeBound`), not a charge built into the
model.

The program (`Sharma2017Logarithmic/Protocol.lean`, correctness in
`Sharma2017Logarithmic/Correct.lean`) has 15 colours and a constant number of epochs, so it meets
the bounds of the source.  It is NOT COMPUTABLE: its target function is chosen with the axiom of
choice (`Shared/GenericTargets.lean`); the model sets no computability condition on a program.

| source | Lean name | status |
|---|---|---|
| [Sharma2021Constant] Thm 1 p. 3, Table 2 p. 32, the row at the model | `obligation_Sharma2021Constant_lights_async_time_3_discharged` | PROVED (own program: 15 colours, constant epochs) |
| the solver (program and epoch analysis) | `Solver.constant_solver_exists` | PROVED (#1738, own program) |
| every uniform program admits every well-formed world | `uniform_admits` | PROVED |
| a two-robot instance of the model (non-vacuity) | `twoWorld` | DEFINED (well-formedness proved inside) |
| the printed 47-colour algorithm of [Sharma2021Constant] | none | NOT STATED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2021Constant

open MobilityMatters.Formalization

/-- The start of two robots at `(0,0)` and `(1,0)`. -/
noncomputable def twoStart : MobilityMatters.Plane.Config 2 :=
  fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P)

/-- The two starting points are distinct. -/
theorem twoStart_injective : Function.Injective twoStart := by
  intro i j h
  have h0 := congrArg (fun p : MobilityMatters.Plane.P => p 0) h
  simp [twoStart] at h0
  exact Fin.ext (by exact_mod_cast h0)

/-- A well-formed world of the model with two robots (non-vacuity of the class `finite`). -/
noncomputable def twoWorld : (MobilityMatters.Assemble.Plane.Compose.compose
    MobilityMatters.Survey.MutualVisibility.Models.axes_lights_async_time
    MobilityMatters.Survey.MutualVisibility.Models.goal_lights_async_time
    MobilityMatters.Survey.MutualVisibility.Models.parts_lights_async_time).World :=
  ⟨⟨2, ⟨twoStart, 0⟩⟩, ⟨le_refl 2, trivial, twoStart_injective⟩⟩

/-- Every uniform program admits every well-formed world of the model. -/
theorem uniform_admits (u : MobilityMatters.Survey.MutualVisibility.Models.model_lights_async_time.Algo)
    (w : MobilityMatters.Survey.MutualVisibility.Models.model_lights_async_time.World) :
    MobilityMatters.Survey.MutualVisibility.Models.model_lights_async_time.admits u w := by
  classical
  have hk := w.2.1
  change (MobilityMatters.Assemble.Plane.Compose.uniformRun _ _ _ _ u () w.1.1).1 = w.1.1
  simp [MobilityMatters.Assemble.Plane.Compose.uniformRun, hk]

/-- [Sharma2021Constant] Theorem 1: 47 colours, O(1) epochs in ASYNC -/
theorem obligation_Sharma2021Constant_lights_async_time_3_discharged :
    Claims.mutual_visibility.obligation_Sharma2021Constant_lights_async_time_3_at_model := by
  obtain ⟨u, C, hu⟩ := Solver.constant_solver_exists
  refine ⟨u, 0, ⟨⟨twoWorld, ?_⟩, fun w hw => (hu w hw.1).1, trivial,
    ⟨⟨C, fun w hw => ?_⟩, fun w hw => (hu w hw.1).2.1⟩,
    fun w hw => (hu w hw.1).2.2.2⟩⟩
  · exact ⟨uniform_admits u twoWorld, trivial⟩
  · have := (hu w hw.1).2.2.1
    simp only [Nat.mul_one] at *
    omega

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2021Constant
