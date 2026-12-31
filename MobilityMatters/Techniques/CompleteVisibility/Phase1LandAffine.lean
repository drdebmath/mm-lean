module

public import MobilityMatters.Techniques.CompleteVisibility.Phase1Rules

@[expose] public section

/-!
# Affine transport of the boundary landing

| Source | Lean declarations | Status |
| --- | --- | --- |
| Sharma2016Complete, Phase 1; two-round endpoint construction in #1944 | Phase1LandAffine | Proof obligations for the construction |
| same | `p1_land_image_iff` | PROVED: `P1Land` commutes with an affine equivalence mapping one corner set onto the other |

The proof transports the directed edge (supporting functional pulled back along the inverse
linear part), uses that affine maps commute with the centroid of a nonempty finite set, and
observes that the two affine coordinates and the encoded output parameter are unchanged.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- An affine equivalence `e` sends `p + w` to `e p + e.linear w`: the translation by `w` becomes the translation by the linear part applied to `w`. -/
theorem p1LandAff_key (e : P ≃ᵃ[ℝ] P) (p w : P) : e (p + w) = e p + e.linear w := by
  calc e (p + w) = e (w +ᵥ p) := by rw [vadd_eq_add, add_comm w p]
    _ = e.linear w +ᵥ e p := e.map_vadd p w
    _ = e p + e.linear w := by rw [vadd_eq_add]; exact add_comm _ _

/-- The linear part of an affine equivalence `e` maps the difference `b - a` to `e b - e a`. -/
theorem p1LandAff_lin (e : P ≃ᵃ[ℝ] P) (a b : P) : e.linear (b - a) = e b - e a := by
  have h := p1LandAff_key e a (b - a)
  have h2 : a + (b - a) = b := by abel
  rw [h2] at h
  rw [h]
  abel

/-- If the corner set `D` is the image of `C` under the affine equivalence `e`, then a directed edge `P1Edge C a b` is carried to the directed edge `P1Edge D (e a) (e b)`. The supporting functional is pulled back along the inverse linear part of `e`. -/
theorem p1LandAff_edge (e : P ≃ᵃ[ℝ] P) (C D : Finset P)
    (hD : (D : Set P) = e '' (C : Set P)) {a b : P} (h : P1Edge C a b) :
    P1Edge D (e a) (e b) := by
  obtain ⟨ha, hb, hab, L, hL0, hL⟩ := h
  refine ⟨?_, ?_, ?_, L.comp e.linear.symm.toLinearMap, ?_, ?_⟩
  · have h1 : e a ∈ (D : Set P) := by rw [hD]; exact ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mp h1
  · have h1 : e b ∈ (D : Set P) := by rw [hD]; exact ⟨b, hb, rfl⟩
    exact Finset.mem_coe.mp h1
  · intro h
    exact hab (e.injective h)
  · have h1 : e.linear.symm (e b - e a) = b - a := by
      rw [← p1LandAff_lin]; exact e.linear.symm_apply_apply _
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1]
    exact hL0
  · intro y hy hya hyb
    have h1 : y ∈ (D : Set P) := Finset.mem_coe.mpr hy
    rw [hD] at h1
    obtain ⟨y', hy', rfl⟩ := h1
    have h2 : e.linear.symm (e y' - e a) = y' - a := by
      rw [← p1LandAff_lin]; exact e.linear.symm_apply_apply _
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h2]
    exact hL y' hy' (fun h => hya (by rw [h])) (fun h => hyb (by rw [h]))

/-- If `D` is the image of the nonempty corner set `C` under the affine equivalence `e`, the centroid of `D` is `e` applied to the centroid of `C` (affine maps commute with centroids). -/
theorem p1LandAff_centroid (e : P ≃ᵃ[ℝ] P) (C D : Finset P)
    (hD : (D : Set P) = e '' (C : Set P)) (hne : C.Nonempty) :
    D.centroid ℝ id = e (C.centroid ℝ id) := by
  have hD' : D = C.map ⟨e, e.injective⟩ := by
    ext y
    have h := Set.ext_iff.mp hD y
    simp only [Finset.mem_coe, Set.mem_image] at h
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact h
  have hw : C.sum (C.centroidWeights ℝ) = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ C hne
  rw [hD', Finset.centroid_map]
  simp only [Finset.centroid_def]
  exact (C.map_affineCombination id _ hw e.toAffineMap).symm

/-- Forward direction of the transport: if `P1Land E C x q` holds and `D` is the image of `C` under the affine equivalence `e`, then `P1Land E D (e x) (e q)` holds, with the same two affine coordinates and the same encoded output parameter. -/
theorem p1LandAff_fwd (E : P1Code) (e : P ≃ᵃ[ℝ] P) (C D : Finset P)
    (hD : (D : Set P) = e '' (C : Set P)) (x q : P) (h : P1Land E C x q) :
    P1Land E D (e x) (e q) := by
  obtain ⟨a, b, u, v, hedge, hx, hq⟩ := h
  have hne : C.Nonempty := ⟨a, hedge.1⟩
  refine ⟨e a, e b, u, v, p1LandAff_edge e C D hD hedge, ?_, ?_⟩
  · rw [p1LandAff_centroid e C D hD hne, hx, p1LandAff_key, p1LandAff_key, map_smul, map_smul,
      p1LandAff_lin, p1LandAff_lin]
  · rw [hq, p1LandAff_key, map_smul, p1LandAff_lin]

/-- `P1Land` commutes with an affine equivalence mapping the corner set `C` onto `D`: `P1Land E D (e x) (e q)` holds if and only if `P1Land E C x q` holds. The converse uses the forward direction for `e.symm`. -/
theorem p1_land_image_iff (E : P1Code) (e : P ≃ᵃ[ℝ] P) (C D : Finset P)
    (hD : (D : Set P) = e '' (C : Set P)) (x q : P) :
    P1Land E D (e x) (e q) ↔ P1Land E C x q := by
  refine ⟨fun h => ?_, p1LandAff_fwd E e C D hD x q⟩
  have hC : (C : Set P) = e.symm '' (D : Set P) := by
    rw [hD, Set.image_image]
    simp
  have := p1LandAff_fwd E e.symm D C hC (e x) (e q) h
  simpa using this

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
