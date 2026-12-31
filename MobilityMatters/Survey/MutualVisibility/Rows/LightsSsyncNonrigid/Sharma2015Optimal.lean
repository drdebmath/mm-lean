module

public import MobilityMatters.Formalization.Bound.MutualVisibility.LightsSsyncNonrigid
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Sharma2015Optimal.Solver
public import MobilityMatters.Survey.MutualVisibility.Shared.TwostartInjective

@[expose] public section

/-!
# Mutual visibility, Lights SSYNC non-rigid: [Sharma2015Optimal] Theorem 3(a), Theorem 6: two colours suffice

Hub task #1706 (subtask of #919).  Status: PROVED (no conditions: the subtask
`Solver.two_colour_solver_exists`, hub task #1723, is proved).

**Program used (honest scope).**  The row is proved by the accepted one-state perpendicular
program of hub task #920 ported to the lights model with a constant light
(`Solver.lightsPerpendicularProgram` with `FstaSsync.Solver.chosenMove`, one colour), not by
[Sharma2015Optimal] Algorithm 1 p. 202 with its palette {Off, External}.  This proves the row as
stated: the ClaimT is an existence statement (some program with at most 2 colours that solves the
goal on every admitted instance), and a one-colour program has at most 2 colours.  The source's
correctness proof of Algorithm 1 (sects. 3-4 pp. 203-207, Lemma 11 stated without proof) is not
formalised here.

The row `obligation_Sharma2015Optimal_lights_ssync_nonrigid_1` is `ClaimT
model_lights_ssync_nonrigid finite (atMost 2) finite finite`.  It follows from one uniform
program that uses at most two colours and solves the goal on every admitted instance
(`Solver.two_colour_solver_exists`, the algorithmic content of [Sharma2015Optimal] Theorem 3(a)
p. 198, Theorem 6 p. 207, Algorithm 1 p. 202): with the team class `finite` the covered instances
are the admitted ones, and every uniform program admits every well-formed world
(`Compose.composeT_admits`), so the two-robot world `twoWorld` witnesses non-vacuity.

| source | Lean name | status |
|---|---|---|
| [Sharma2015Optimal] Thm 3(a) p. 198, Thm 6 p. 207, the row at the model | `obligation_Sharma2015Optimal_lights_ssync_nonrigid_1_discharged` | PROVED (by the #920-port program, existence) |
| a two-robot instance of the model (non-vacuity) | `twoWorld` | PROVED |
| a solver with at most 2 colours (#920 program, lights port, one colour) | `Solver.two_colour_solver_exists` | PROVED (#1723) |
| [Sharma2015Optimal] Algorithm 1 p. 202 and its analysis, sects. 3-4 | — | NOT FORMALISED (not needed for the row) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Sharma2015Optimal

open MobilityMatters.Formalization

/-- The start of two robots at `(0,0)` and `(1,0)`. -/
noncomputable def twoStart : MobilityMatters.Plane.Config 2 :=
  fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P)

/-- The two starting points are distinct. -/
theorem twoStart_injective : Function.Injective twoStart :=
  MobilityMatters.Survey.MutualVisibility.Shared.injective_of_eq_smul twoStart fun _ => rfl

/-- A well-formed world of the model with two robots (non-vacuity of the class `finite`). -/
noncomputable def twoWorld : (MobilityMatters.Assemble.Plane.Compose.compose
    MobilityMatters.Survey.MutualVisibility.Models.axes_lights_ssync_nonrigid
    MobilityMatters.Survey.MutualVisibility.Models.goal_lights_ssync_nonrigid
    MobilityMatters.Survey.MutualVisibility.Models.parts_lights_ssync_nonrigid).World :=
  ⟨⟨2, ⟨twoStart, 0⟩⟩, ⟨le_refl 2, trivial, twoStart_injective⟩⟩

/-- [Sharma2015Optimal] Theorem 3(a) p. 198, Theorem 6 p. 207: two colours suffice for
collision-free mutual visibility in non-rigid SSYNC (n and delta unknown). -/
theorem obligation_Sharma2015Optimal_lights_ssync_nonrigid_1_discharged :
    Claims.mutual_visibility.obligation_Sharma2015Optimal_lights_ssync_nonrigid_1_at_model := by
  obtain ⟨u, hu⟩ := Solver.two_colour_solver_exists
  refine ⟨u, 0, ⟨twoWorld, ?_⟩, fun w hw => (hu w hw.1).1, trivial, trivial,
    fun w hw => (hu w hw.1).2⟩
  exact ⟨MobilityMatters.Assemble.Plane.Compose.composeT_admits _ rfl u twoWorld, trivial⟩

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Sharma2015Optimal
