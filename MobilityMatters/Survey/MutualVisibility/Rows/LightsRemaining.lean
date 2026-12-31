module

public import MobilityMatters.Formalization.Claims.MutualVisibility.Lights
public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Lights
public import MobilityMatters.Survey.MutualVisibility.Rows.Lights.Sharma2016Complete.ProtocolTwo

@[expose] public section

/-!
# Mutual visibility, "Lights, SSYNC, rigid": the constant-time rows (hub task #918)

Model `model_lights` (accepted source contract #292).  The two-colour rows are proved in
`Rows/Lights/TwoColourRows.lean` (#1968) and are only cited here.  The two constant-time rows
follow here from `ProtocolTwo.solver_exists` (#7005): one program with 5 colours that reaches the
goal within 4 epochs on every admitted instance.  With the team class `finite` the covered
instances are the admitted ones, and `admitted_exists` gives non-vacuity.

**The program is our own, not the printed one.**  [Sharma2016Complete] p. 343 omits its SSYNC
rules; its algorithm (12 colours, 13 rounds) is not formalised.  The target function of our
program is chosen by transfinite recursion and is NOT COMPUTABLE; `model_lights` puts no
computability condition on a program.  The goal reads positional stopping (`StoppedFrom`), more
demanding than the sources' irrevocable termination (finding PE-weak-termination).  The teams of
the model have at least two robots; the source also allows one robot.

Each theorem below states the generated row at `model_lights` with `model_lights_assumptions`,
which is by definition the bound statement `<row>_at_model` of
`Formalization/Bound/MutualVisibility/Lights.lean` (not imported, to keep the closure at 60 files).

| source | row (bound statement `_at_model`) | Lean | status |
|---|---|---|---|
| [DiLuna2017Mutual] Thm 1.1(b) p. 5 (2 colours) | `obligation_DiLuna2017Mutual_lights_0` | `LightsTwoColour.obligation_DiLuna2017Mutual_lights_0_discharged` (#1968) | PROVED there |
| survey colour optimality, upper half (2 colours) | `obligation_optimal_colours_lights_upper` | `LightsTwoColour.obligation_optimal_colours_lights_upper_discharged` (#1968) | PROVED there |
| [Sharma2016Complete] Thm 5 p. 344, Thm 1 p. 329 (at most 12 colours, O(1) rounds) | `obligation_Sharma2016Complete_lights_1` | `obligation_Sharma2016Complete_lights_1_discharged` | PROVED (own program, see above) |
| survey time optimality, upper half (O(1), at most 12 colours) | `obligation_optimal_time_lights_upper` | `obligation_optimal_time_lights_upper_discharged` | PROVED (definitionally the row above) |
| [DiLuna2017Mutual] §7 p. 55 (one-colour lower bound) | `obligation_lb_DiLuna2017Mutual_lights_0` | — | NOT STATED (needs irrevocable termination, fn. 1 p. 55) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- Every program of `model_lights` admits an instance: two robots at `(0,0)` and `(1,0)`. -/
theorem admitted_exists (u : model_lights.Algo) :
    ∃ w : model_lights.World, model_lights.admits u w :=
  ⟨⟨⟨2, ⟨fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P), 0⟩⟩,
      ⟨le_refl 2, trivial, fun i j h => Fin.ext (by
        have h0 := congrArg (fun p : MobilityMatters.Plane.P => p 0) h
        simpa using h0)⟩⟩,
    MobilityMatters.Assemble.Plane.Compose.composeT_admits _ rfl u _⟩

/-- [Sharma2016Complete] Thm 5 p. 344 (Thm 1 p. 329): mutual visibility with at most 12 colours
in `O(1)` epochs under rigid SSYNC, for one program and every team.  The witness is our own
program (`ProtocolTwo`), not the printed algorithm. -/
theorem obligation_Sharma2016Complete_lights_1_discharged :
    Claims.mutual_visibility.obligation_Sharma2016Complete_lights_1
      (M := model_lights) (hassumptions := model_lights_assumptions) := by
  obtain ⟨u, C, hu⟩ := Lights.Sharma2016Complete.ProtocolTwo.solver_exists
  obtain ⟨w₀, h₀⟩ := admitted_exists u
  exact ⟨u, C, ⟨w₀, h₀, trivial⟩, fun w hw => (hu w hw.1).1, trivial,
    ⟨⟨C, fun w hw => by have := (hu w hw.1).2.2.2; simp only [mul_one]; omega⟩,
      fun w hw => (hu w hw.1).2.2.1⟩,
    fun w hw => (hu w hw.1).2.1⟩

/-- Survey time optimality, upper half: `O(1)` epochs with at most 12 colours. -/
theorem obligation_optimal_time_lights_upper_discharged :
    Claims.mutual_visibility.obligation_optimal_time_lights_upper
      (M := model_lights) (hassumptions := model_lights_assumptions) :=
  obligation_Sharma2016Complete_lights_1_discharged

end MobilityMatters.Survey.MutualVisibility.LightsRemaining
