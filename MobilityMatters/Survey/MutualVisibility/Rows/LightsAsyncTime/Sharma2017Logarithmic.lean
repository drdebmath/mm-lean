module

public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2017Logarithmic.Solver

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid: [Sharma2017Logarithmic] Theorem 1.1: 25 colours, O(log n) epochs in ASYNC

Hub task #1701 (a piece of #921).  Status: PROVED, **by our own program, not by the printed
algorithm** of [Sharma2017Logarithmic].

The row `obligation_Sharma2017Logarithmic_lights_async_time_2` is `ClaimT model_lights_async_time
finite (atMost 25) finite (bigO (fun w => log2 (size w)))`.  It follows from one uniform program
and one constant `C` that use at most 25 colours, have bounded time at most `C * log2 (size w) + C`
epochs and solve the goal on every admitted instance (`Solver.logarithmic_solver_exists`, hub task
#1733).  With the team class `finite` the covered instances are the admitted ones, and every uniform
program admits every well-formed world (`uniform_admits`), so the two-robot world `twoWorld`
witnesses non-vacuity.  The time bound is the solver's own epoch count (`Parts.events.timeBound`),
not a charge built into the model.

The program (`Protocol.lean`, correctness in `Correct.lean`) has 15 colours and a constant number of
epochs, so it meets the bounds of the source.  It is NOT COMPUTABLE: its target function is chosen
with the axiom of choice (`Shared/GenericTargets.lean`); the model sets no computability condition
on a program.  The printed 25-colour algorithm is not formalised: the source omits its
synchronization rules (p. 517) and rules of Stages 1.3 and 1.5.2 (pp. 519-520), and in
one stage configuration, not shown reachable, its printed Stage 1.4 move (Section V.D, p. 519) sends
two robots to one point (`Program.lean`, `perpendicular_collision`).

| source | Lean name | status |
|---|---|---|
| [Sharma2017Logarithmic] Thm 1.1 p. 2, Table I p. 2, the row at the model | `obligation_Sharma2017Logarithmic_lights_async_time_2_discharged` | PROVED (own program: 15 colours, constant epochs) |
| the solver (program and epoch analysis) | `Solver.logarithmic_solver_exists` | PROVED (#1733, own program) |
| every uniform program admits every well-formed world | `uniform_admits` | PROVED |
| a two-robot instance of the model (non-vacuity) | `twoWorld` | PROVED |
| the printed 25-colour algorithm of [Sharma2017Logarithmic] | none | NOT STATED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic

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
theorem uniform_admits
    (u : MobilityMatters.Survey.MutualVisibility.Models.model_lights_async_time.Algo)
    (w : MobilityMatters.Survey.MutualVisibility.Models.model_lights_async_time.World) :
    MobilityMatters.Survey.MutualVisibility.Models.model_lights_async_time.admits u w := by
  classical
  have hk := w.2.1
  change (MobilityMatters.Assemble.Plane.Compose.uniformRun _ _ _ _ u () w.1.1).1 = w.1.1
  simp [MobilityMatters.Assemble.Plane.Compose.uniformRun, hk]

/-- [Sharma2017Logarithmic] Theorem 1.1: 25 colours, O(log n) epochs in ASYNC -/
theorem obligation_Sharma2017Logarithmic_lights_async_time_2_discharged :
    Claims.mutual_visibility.obligation_Sharma2017Logarithmic_lights_async_time_2_at_model := by
  obtain ⟨u, C, hu⟩ := Solver.logarithmic_solver_exists
  refine ⟨u, 0, ⟨⟨twoWorld, ?_⟩, fun w hw => (hu w hw.1).1, trivial,
    ⟨⟨C, fun w hw => (hu w hw.1).2.2.1⟩, fun w hw => (hu w hw.1).2.1⟩,
    fun w hw => (hu w hw.1).2.2.2⟩⟩
  exact ⟨uniform_admits u twoWorld, trivial⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic
