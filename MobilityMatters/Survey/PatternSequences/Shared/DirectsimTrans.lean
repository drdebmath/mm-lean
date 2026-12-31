module

public import MobilityMatters.Formalization.Framework.Symmetricity

@[expose] public section

/-!
# Transitivity of `DirectSim` for `pattern-sequences`

Hub task #7049: the common proof of the four local copies of the transitivity of
`DirectSim` (`Das2015/BiCircular.lean`, `Das2015/ThreeRobots.lean`,
`Lights/AsymmetricColours.lean` as `sim_trans`, and `Lights/SymmetricPlans.lean` as
`Fan.directSim_trans`).  All four unfold `DirectSim` to an image by a `dirSim` and
compose the two direct similarities; this file factors that single composition.

Imports only `Formalization.Framework.Symmetricity`, where `dirSim` and `DirectSim`
live, so no file importing it gains an upward dependency.  No survey claim.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Shared

open MobilityMatters.Plane
open MobilityMatters.Formalization.Symmetricity

noncomputable section

/-- Two points with the same coordinates are equal. -/
theorem pext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The composition of two direct similarities. -/
theorem dirSim_comp (r θ r' θ' : ℝ) (a a' x : P) :
    dirSim r θ a (dirSim r' θ' a' x) = dirSim (r * r') (θ + θ') (dirSim r θ a a') x := by
  apply pext <;>
    simp only [dirSim, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add,
      Real.sin_add] <;> ring

/-- `DirectSim` is transitive. -/
theorem directSim_trans {U V W : Finset P} (h : DirectSim U V) (h' : DirectSim V W) :
    DirectSim U W := by
  obtain ⟨r, hr, θ, a, rfl⟩ := h
  obtain ⟨r', hr', θ', a', rfl⟩ := h'
  refine ⟨r' * r, mul_pos hr' hr, θ' + θ, dirSim r' θ' a' a, ?_⟩
  rw [Finset.image_image]
  exact Finset.image_congr fun x _ => dirSim_comp _ _ _ _ _ _ _

end

end MobilityMatters.Survey.PatternSequences.Shared
