module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules

@[expose] public section

/-!
# Affine transport of the eligible move

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1ShiftAffine | Proof obligations for the construction |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- An affine equivalence moves a point along a vector by the linear part of the vector. -/
theorem p1a_map_add_smul (e : P ≃ᵃ[ℝ] P) (x w : P) (r : ℝ) :
    e (x + r • w) = e x + r • e.linear w := by
  have h := e.map_vadd x (r • w)
  simp only [vadd_eq_add, map_smul] at h
  rw [add_comm x (r • w), h, add_comm]

/-- Differences are carried by the linear part. -/
theorem p1a_sub (e : P ≃ᵃ[ℝ] P) (y x : P) : e y - e x = e.linear (y - x) := by
  have h := p1a_map_add_smul e x (y - x) 1
  rw [one_smul, one_smul, add_sub_cancel] at h
  rw [h, add_sub_cancel_left]

/-- The point on a ray from `x` through `a`, after the map. -/
theorem p1a_ray (e : P ≃ᵃ[ℝ] P) (x a : P) (r : ℝ) :
    e (x + r • (a - x)) = e x + r • (e a - e x) := by
  rw [p1a_map_add_smul, p1a_sub]

/-- An affine map of the plane keeps collinear sets collinear. -/
theorem p1a_collinear_image (f : P →ᵃ[ℝ] P) {s : Set P} (h : Collinear ℝ s) :
    Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simp [collinear_empty]
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp0).1 h
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp0)).2 ⟨f.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by rw [AffineMap.map_vadd, LinearMap.map_smul]⟩

/-- One direction: eligibility is preserved by an affine equivalence. -/
theorem p1a_eligible_image (e : P ≃ᵃ[ℝ] P) (S : Set P) (x q : P)
    (h : P1Eligible S x q) : P1Eligible (e '' S) (e x) (e q) := by
  obtain ⟨⟨a, ha, b, hb, u, v, hu, hv, huv, hq⟩, ⟨L, hL, hLq⟩, hclear⟩ := h
  refine ⟨⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, u, v, hu, hv, huv, ?_⟩,
    ⟨L.comp e.linear.symm.toLinearMap, ?_, ?_⟩, ?_⟩
  · have hq' : q = x + (1 : ℝ) • (u • (a - x) + v • (b - x)) := by
      rw [hq, one_smul, add_assoc]
    rw [hq', p1a_map_add_smul, one_smul, map_add, map_smul, map_smul, ← p1a_sub e a x,
      ← p1a_sub e b x, add_assoc]
  · rintro _ ⟨y, hy, rfl⟩ hne
    have hyx : y ≠ x := fun h => hne (by rw [h])
    simpa [p1a_sub] using hL y hy hyx
  · simpa [p1a_sub] using hLq
  · rintro _ ⟨a, ha, rfl⟩ hax _ ⟨b, hb, rfl⟩ hbx r s hr hs hne hcol
    have hax' : a ≠ x := fun h => hax (by rw [h])
    have hbx' : b ≠ x := fun h => hbx (by rw [h])
    rw [← p1a_ray e x a r, ← p1a_ray e x b s] at hne hcol
    refine hclear a ha hax' b hb hbx' r s hr hs ?_ ?_
    · intro heq
      exact hne (by rw [heq])
    · have h2 := p1a_collinear_image e.symm.toAffineMap hcol
      simpa [Set.image_insert_eq, Set.image_singleton] using h2

theorem p1_eligible_image_iff (e : P ≃ᵃ[ℝ] P) (S : Set P) (x q : P) :
    P1Eligible (e '' S) (e x) (e q) ↔ P1Eligible S x q := by
  refine ⟨fun h => ?_, p1a_eligible_image e S x q⟩
  have h2 := p1a_eligible_image e.symm (e '' S) (e x) (e q) h
  have himg : e.symm '' (e '' S) = S := by
    rw [Set.image_image]
    simp
  rwa [himg, e.symm_apply_apply, e.symm_apply_apply] at h2

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
