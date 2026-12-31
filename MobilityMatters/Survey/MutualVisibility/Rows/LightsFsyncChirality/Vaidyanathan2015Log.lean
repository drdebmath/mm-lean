module

public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsFsyncChirality
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsFsyncChirality.Vaidyanathan2015Log.Solver

@[expose] public section

/-!
# Mutual visibility, Lights FSYNC rigid chirality: [Vaidyanathan2015Log] Theorem 11: 12 colours, O(log N) rounds, N ≥ 4

Hub task #1710 (split from #923).  Status: PROVED, through the solver of subtask #1741
(`Solver.vaidyanathan_solver_exists`, sorry-free: the 8-round 12-colour program of
[Sharma2016Complete] Thm 4 p. 342, so `C = 8` and the time is at most `8 * log2 size + 8`).

The row `obligation_Vaidyanathan2015Log_lights_fsync_chirality_0` is `ClaimT
model_lights_fsync_chirality (atLeast 4) (atMost 12) finite (bigO (fun w => log2 (size w)))`.  It
follows from one uniform program and one constant `C` that, on every admitted instance with at
least 4 robots, use at most 12 colours, have bounded time at most `C * log2 (size w) + C` rounds and
solve the goal (`Solver.vaidyanathan_solver_exists`, the algorithmic content of [Vaidyanathan2015Log]
Theorem 11 p. 10, §IV–IX): the covered instances of the class `atLeast 4` are the admitted ones with
team at least 4, and every uniform program admits every well-formed world
(the uniform run on a team the family allows has that team), so the four-robot world `fourWorld` witnesses non-vacuity.  The time
bound is the solver's own round count, not a charge built into the model.

| source | Lean name | status |
|---|---|---|
| [Vaidyanathan2015Log] Thm 11 p. 10, the row at the model | `obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_discharged` | PROVED |
| a four-robot instance of the model (non-vacuity, N ≥ 4) | `fourWorld` | PROVED |
| the solver (algorithm, phases and round analysis) | `Solver.vaidyanathan_solver_exists` | PROVED (subtask #1741 and its pieces #4000-#4003) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log

open MobilityMatters.Formalization

/-- The start of four robots at `(0,0)`, `(1,0)`, `(2,0)`, `(3,0)`. -/
noncomputable def fourStart : MobilityMatters.Plane.Config 4 :=
  fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P)

/-- The four starting points are distinct. -/
theorem fourStart_injective : Function.Injective fourStart := by
  intro i j h
  have h0 := congrArg (fun p : MobilityMatters.Plane.P => p 0) h
  simp [fourStart] at h0
  exact Fin.ext (by exact_mod_cast h0)

/-- A well-formed world of the model with four robots (non-vacuity of the class `atLeast 4`). -/
noncomputable def fourWorld : (MobilityMatters.Assemble.Plane.Compose.compose
    MobilityMatters.Survey.MutualVisibility.Models.axes_lights_fsync_chirality
    MobilityMatters.Survey.MutualVisibility.Models.goal_lights_fsync_chirality
    MobilityMatters.Survey.MutualVisibility.Models.parts_lights_fsync_chirality).World :=
  ⟨⟨4, ⟨fourStart, 0⟩⟩, ⟨by simp [MobilityMatters.Assemble.Plane.TeamOk,
    MobilityMatters.Survey.MutualVisibility.Models.goal_lights_fsync_chirality,
    MobilityMatters.Problems.GatherAny], trivial, fourStart_injective⟩⟩

/-- [Vaidyanathan2015Log] Theorem 11, p. 10: N ≥ 4 robots with 12-colour lights reach complete
visibility in O(log N) rounds (FSYNC, chirality, rigid). -/
theorem obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_discharged :
    Claims.mutual_visibility.obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_at_model := by
  obtain ⟨u, C, hu⟩ := Solver.vaidyanathan_solver_exists
  refine ⟨u, 0, ⟨⟨fourWorld, ?_, ?_⟩, fun w hw => (hu w hw.1 hw.2).1, trivial,
    ⟨⟨C, fun w hw => (hu w hw.1 hw.2).2.2.1⟩, fun w hw => (hu w hw.1 hw.2).2.1⟩,
    fun w hw => (hu w hw.1 hw.2).2.2.2⟩⟩
  · have hk : MobilityMatters.Assemble.Plane.TeamOk
        MobilityMatters.Survey.MutualVisibility.Models.goal_lights_fsync_chirality.team 4 :=
      fourWorld.2.1
    change (MobilityMatters.Assemble.Plane.Compose.uniformRun _ _ _ _ u () 4).1 = 4
    classical
    simp [MobilityMatters.Assemble.Plane.Compose.uniformRun, hk]
  · show 4 ≤ 4
    exact le_refl 4

end MobilityMatters.Survey.MutualVisibility.LightsFsyncChirality.Vaidyanathan2015Log
