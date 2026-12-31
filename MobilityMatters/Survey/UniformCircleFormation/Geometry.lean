module

public import MobilityMatters.Survey.UniformCircleFormation.Goal

@[expose] public section

/-! # Regular-polygon geometry independent of plane model assumptions.
Moved verbatim from UniformCircleFormation.Proofs with full names preserved. -/

namespace MobilityMatters.Survey.UniformCircleFormation.Proofs

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Specs
open MobilityMatters.Survey.UniformCircleFormation

/-! ## Geometry: the regular polygons of one and of two points -/

/-- A point of the plane is the vector of its two coordinates. -/
theorem uc_point_eta (p : P) : p = !₂[p 0, p 1] := by
  ext i; fin_cases i <;> simp

/-- **Two distinct points are a regular 2-gon**: the centre is their midpoint, the radius
half their distance, and the angle the direction from the centre to the first point. -/
theorem isRegularPolygon_two {p q : P} (hpq : p ≠ q) :
    IsRegularPolygon (![p, q] : Config 2) := by
  set z : ℂ := ⟨(p 0 - q 0) / 2, (p 1 - q 1) / 2⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h
    apply hpq
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp [hz] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  refine ⟨!₂[(p 0 + q 0) / 2, (p 1 + q 1) / 2], ‖z‖, Complex.arg z, Equiv.refl _,
    norm_pos_iff.2 hz0, ?_⟩
  have hc : ‖z‖ * Real.cos (Complex.arg z) = (p 0 - q 0) / 2 := by
    rw [Complex.cos_arg hz0, mul_div_cancel₀ _ hn]
  have hs : ‖z‖ * Real.sin (Complex.arg z) = (p 1 - q 1) / 2 := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ hn]
  intro i
  fin_cases i
  · simp only [ngonVertex, Equiv.refl_apply]
    show p = _
    ext j; fin_cases j <;> simp [hc, hs] <;> ring
  · simp only [ngonVertex, Equiv.refl_apply]
    show q = _
    have h1 : ∀ x : ℝ, x = Real.pi → Complex.arg z + x = Complex.arg z + Real.pi := by
      intro x hx; rw [hx]
    rw [h1 _ (by push_cast; ring), Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg, hc, hs]
    ext j; fin_cases j <;> simp <;> ring

/-- A configuration of two robots on distinct points is a regular 2-gon. -/
theorem isRegularPolygon_of_two {c : Config 2} (h : c 0 ≠ c 1) : IsRegularPolygon c := by
  have hc : c = ![c 0, c 1] := by
    funext i; fin_cases i <;> rfl
  rw [hc]; exact isRegularPolygon_two h

/-- **All the robots on one point are no regular polygon**, for `k ≥ 2` robots: the
vertices of a regular polygon are distinct (`isRegularPolygon_injective`). -/
theorem not_isRegularPolygon_const {k : ℕ} (hk : 2 ≤ k) (p : P) :
    ¬ IsRegularPolygon (fun _ => p : Config k) := by
  intro h
  have h01 := isRegularPolygon_injective h
    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) rfl
  exact absurd (congrArg Fin.val h01) (by simp)


end MobilityMatters.Survey.UniformCircleFormation.Proofs
