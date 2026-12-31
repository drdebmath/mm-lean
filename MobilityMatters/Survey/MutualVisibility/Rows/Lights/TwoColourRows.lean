module

public import MobilityMatters.Survey.MutualVisibility.Readiness
public import MobilityMatters.Formalization.Bound.MutualVisibility.Lights
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.MutualVisibility.Rows.Lights.DiLuna2017Mutual.Solver
public import MobilityMatters.Survey.MutualVisibility.Shared.TwostartInjective

@[expose] public section

/-!
# Mutual visibility, "Lights, SSYNC, rigid": the two-colour rows (hub task #1968)

Model `model_lights` (accepted source contract #292).  The two rows below follow from the
two-colour solver of #1917 (`Lights.DiLuna2017Mutual.Solver.two_colour_solver_exists`) alone; this
package deliberately does not import the constant-time solver stub of #1918
(`Rows/Lights/Sharma2016Complete/Solver.lean`) nor `Rows/LightsRemaining.lean` (#918), which
carries the same derivations and should import this file instead.

With the team class `finite` the covered instances are the admitted ones, every uniform program
admits every well-formed world (`Compose.composeT_admits`), and the two-robot world `twoWorld`
gives non-vacuity.  The goal reads positional stopping (`StoppedFrom`), more demanding than the
source's irrevocable termination.

The program is the #920 perpendicular program ported to lights (an existence proof);
DiLuna's Algorithm Shrink itself is not formalised.

| source | row (bound statement `_at_model`) | Lean | status |
|---|---|---|---|
| [DiLuna2017Mutual] Thm 1.1(b) p. 5 (2 colours) | `obligation_DiLuna2017Mutual_lights_0` | `obligation_DiLuna2017Mutual_lights_0_discharged` | PROVED |
| survey colour optimality, upper half (2 colours) | `obligation_optimal_colours_lights_upper` | `obligation_optimal_colours_lights_upper_discharged` | PROVED (`Readiness.optimal_colours_lights_upper_of` from the row above) |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsTwoColour

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- The start of two robots at `(0,0)` and `(1,0)`. -/
noncomputable def twoStart : MobilityMatters.Plane.Config 2 :=
  fun i => ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P)

/-- The two starting points are distinct. -/
theorem twoStart_injective : Function.Injective twoStart :=
  MobilityMatters.Survey.MutualVisibility.Shared.injective_of_eq_smul twoStart fun _ => rfl

/-- A well-formed world of `model_lights` with two robots (non-vacuity of the class `finite`). -/
noncomputable def twoWorld : (MobilityMatters.Assemble.Plane.Compose.compose
    axes_lights goal_lights parts_lights).World :=
  ⟨⟨2, ⟨twoStart, 0⟩⟩, ⟨le_refl 2, trivial, twoStart_injective⟩⟩

/-- [DiLuna2017Mutual] Thm 1.1(b) p. 5: mutual visibility with two colours of lights. -/
theorem obligation_DiLuna2017Mutual_lights_0_discharged :
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_0_at_model := by
  obtain ⟨u, hu⟩ := Lights.DiLuna2017Mutual.Solver.two_colour_solver_exists
  refine ⟨u, 0, ⟨twoWorld, ?_⟩, fun w hw => (hu w hw.1).1, trivial, trivial,
    fun w hw => (hu w hw.1).2⟩
  exact ⟨MobilityMatters.Assemble.Plane.Compose.composeT_admits _ rfl u twoWorld, trivial⟩

/-- Survey colour optimality, upper half: two colours suffice. -/
theorem obligation_optimal_colours_lights_upper_discharged :
    Claims.mutual_visibility.obligation_optimal_colours_lights_upper_at_model :=
  MobilityMatters.Survey.MutualVisibility.Readiness.optimal_colours_lights_upper_of _ _
    obligation_DiLuna2017Mutual_lights_0_discharged

end MobilityMatters.Survey.MutualVisibility.LightsTwoColour
