module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Shared plane fact: the two-robot start `(0,0)`, `(1,0)` is injective

Status: PROVED. One reusable lemma replacing four identical proofs of `twoStart_injective` in the
mutual-visibility rows `FstaSsyncRemaining`, `Lights.TwoColourRows`,
`LightsAsyncOneAxis.DiLunaThreeColours` and `LightsSsyncNonrigid.Sharma2015Optimal`. New helper, no
paper attribution, no survey claim.

| source | Lean name | status |
|---|---|---|
| a configuration of two robots at `i • (1,0)` has distinct points | `injective_of_eq_smul` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

/-- A configuration of two robots with robot `i` at `i • (1,0)` puts the robots on distinct points. -/
theorem injective_of_eq_smul (f : MobilityMatters.Plane.Config 2)
    (hf : ∀ i, f i = ((i : ℕ) : ℝ) • (EuclideanSpace.single 0 1 : MobilityMatters.Plane.P)) :
    Function.Injective f := by
  intro i j h
  have h0 := congrArg (fun p : MobilityMatters.Plane.P => p 0) h
  simp [hf] at h0
  exact Fin.ext (by exact_mod_cast h0)

end MobilityMatters.Survey.MutualVisibility.Shared
