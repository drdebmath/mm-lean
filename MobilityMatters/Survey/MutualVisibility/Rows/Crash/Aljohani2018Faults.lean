module

public import MobilityMatters.Formalization.Bound.MutualVisibility.Crash
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoBridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoLine
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoClear
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoCls
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoLimit

@[expose] public section

/-!
# Mutual visibility, "Lights, one crash, SSYNC, rigid, compass": [Aljohani2018Faults] Theorem 1.1

Hub task #1717, split from #926.  Status: PROVED (existence claim, own program).

The row `obligation_Aljohani2018Faults_crash_0` is `ClaimT model_crash (atLeast 3) (atMost 3)
finite finite`.  It follows from one uniform program that, on every instance of at least three
robots, uses at most three colours and solves the goal (`ProgramTwo.crash_solver_of_obligations`
applied to the seven obligations proved in tasks #6938 to #6943).  This is the term of
`Solver.crash_solver_exists` (#1720) with `Solves.alTwo_obligations` (#2994) written out, so that
the import closure stays within 60 files.  Every
uniform program admits every well-formed world of `model_crash` (`uniform_admits`), so the covered
worlds of the class `atLeast 3` are those with at least three robots, and the collinear world of
three robots `threeWorld` witnesses non-vacuity.

**The witness is our own repaired program** `ProgramTwo.alProgramTwo` (task #6921), after
Algorithms 1-3 of the paper (pp. 37-43), not the printed algorithm: the printed rule, read
literally, does not stop (`ProgramTwo.lean`).  The row is the existence claim of Theorem 1.1; it
says nothing about the correctness of the printed algorithm.

| source | Lean name | status |
|---|---|---|
| [Aljohani2018Faults] Thm 1.1 p. 33, the row at the model | `obligation_Aljohani2018Faults_crash_0_discharged` | PROVED (own program) |
| a three-robot instance of the model (non-vacuity) | `threeWorld` | PROVED |
| every uniform program admits every world | `uniform_admits` | PROVED |
| a three-colour solver for N ≥ 3 | `ProgramTwo.crash_solver_of_obligations` (imported) | PROVED (own program) |
| the printed Algorithms 1-3 (pp. 37-43) as a solver | — | NOT STATED (refuted as printed) |

The model is weaker than the source in two points, recorded at `model_crash`: a robot crashes only
at a round boundary, and collisions are read over the correct robots only.
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults

open MobilityMatters.Formalization

/-- The start of three robots on a line, at `(0,0)`, `(1,0)`, `(2,0)`. -/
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
    MobilityMatters.Survey.MutualVisibility.Models.axes_crash
    MobilityMatters.Survey.MutualVisibility.Models.goal_crash
    MobilityMatters.Survey.MutualVisibility.Models.parts_crash).World :=
  ⟨⟨3, ⟨threeStart, 0⟩⟩, ⟨show 2 ≤ 3 by omega, trivial, threeStart_injective⟩⟩

/-- Every uniform program admits every well-formed world of `model_crash`: the uniform run of a
team the family allows has that team. -/
theorem uniform_admits (u : MobilityMatters.Survey.MutualVisibility.Models.model_crash.Algo)
    (w : MobilityMatters.Survey.MutualVisibility.Models.model_crash.World) :
    MobilityMatters.Survey.MutualVisibility.Models.model_crash.admits u w := by
  show (MobilityMatters.Assemble.Plane.Compose.uniformRun _ _ _ _ u () w.1.1).1 = w.1.1
  exact congrArg Sigma.fst (ProgramTwo.uniformRun_crash u w.2.1)

/-- [Aljohani2018Faults] Theorem 1.1 p. 33 (algorithm Sect. 4, analysis Sect. 5): for N >= 3
robots at distinct positions, three colours suffice for collision-free complete visibility
tolerating one crash-faulty robot in SSYNC. -/
theorem obligation_Aljohani2018Faults_crash_0_discharged :
    Claims.mutual_visibility.obligation_Aljohani2018Faults_crash_0_at_model := by
  obtain ⟨u, hu⟩ := ProgramTwo.crash_solver_of_obligations
    ⟨ProgramTwo.bridge_stmt, ProgramTwo.line_stmt, ProgramTwo.corner_step, ProgramTwo.clear_step,
      ProgramTwo.apart_step, ProgramTwo.cls_step, ProgramTwo.limit_stmt⟩
  have hS : ∀ w, Covers MobilityMatters.Survey.MutualVisibility.Models.model_crash
      (Bound.atLeast fun _ => 3) 0 u w ↔
      3 ≤ MobilityMatters.Survey.MutualVisibility.Models.model_crash.team w := fun w =>
    ⟨fun h => h.2, fun h =>
      ⟨uniform_admits u w, h⟩⟩
  show ∃ alg : MobilityMatters.Survey.MutualVisibility.Models.model_crash.Algo, ∃ C : ℕ,
    MeetsOn MobilityMatters.Survey.MutualVisibility.Models.model_crash
      (Covers MobilityMatters.Survey.MutualVisibility.Models.model_crash
        (Bound.atLeast (fun _ => 3)) C alg) (Bound.atMost (fun _ => 3))
      Bound.finite Bound.finite alg
  exact ⟨u, 0, ⟨threeWorld, (hS threeWorld).2 (le_refl 3)⟩,
    fun w hw => (hu w ((hS w).1 hw)).1, trivial, trivial,
    fun w hw => (hu w ((hS w).1 hw)).2⟩

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults
