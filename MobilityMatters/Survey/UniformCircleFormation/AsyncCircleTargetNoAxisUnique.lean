module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetReadyExists
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTentativeAnalogous

@[expose] public section

/-!
# Target images of Valid and Ready sets: uniqueness, stability, analogy

Source: [Flocchini2017Uniform] (arXiv version), §4.1: the point-target correspondence pp. 25-26
and Remark 4.1.13 (uniqueness; the symmetric cases are `target_eq_of_isTargetMap_axis`), the
proof of Lemma 5.3.10 p. 65 (stability under in-sector moves) and Proposition 4.1.22 p. 31 (the
tentative finish set is analogous). Subtask (C) of #1059.

`tna_image_unique` follows from `ft_target_eq` (every point-target correspondence of a Valid set
agrees with `target` on `S`: the symmetric cases `target_eq_of_isTargetMap_axis`, the no-axis
cases `target_eq_of_isTargetMap_noAxis`). Equal values on `I(S)` give equal images, so a tie
between chosen classes does not change the image. `tna_image_stable` transports a correspondence
along the in-sector order isomorphism (`tre_exists_targetMap`, `tre_targetMap_transport`, #1099)
and applies `ft_target_eq` on both sets. `tna_tentative_analogous` is Proposition 4.1.22: the
branch where `P` is a proper subset of an analogy class is direct (one `μ`); the principal and
target-image branches are `tta_principal_analogous` and `tta_target_analogous` (#1100).

| Source | Lean name | Status |
| --- | --- | --- |
| Remark 4.1.13 p. 26, image of `I(S)` (all cases; no-axis via `ft_target_eq`) | `tna_image_unique` | PROVED |
| proof of Lemma 5.3.10 p. 65 (target image under in-sector moves) | `tna_image_stable` | PROVED |
| Prop. 4.1.22 p. 31 (tentative finish set analogous) | `tna_tentative_analogous` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

private theorem tna_mem_int {S : Finset P} {x : P} : x ∈ intPts S ↔ x ∈ S ∧ x ∉ extPts S := by
  unfold intPts extPts
  simp only [Finset.mem_filter]
  tauto

/-- Remark 4.1.13 for the internal points of a Valid and Ready set: any two point-target
correspondences give the same image of `I(S)`. -/
theorem tna_image_unique {S : Finset P} (hn : 5 < S.card) (hS : IsValid S) (hR : IsReady S)
    {τ₁ τ₂ : P → P} (h₁ : IsTargetMap S τ₁) (h₂ : IsTargetMap S τ₂) :
    (intPts S).image τ₁ = (intPts S).image τ₂ := by
  have _ := hn
  have _ := hR
  apply Finset.image_congr
  intro x hx
  have hxS : x ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
  exact (ft_target_eq hS h₁ x hxS).symm.trans (ft_target_eq hS h₂ x hxS)

/-- The target image of `I(S)` is unchanged when the internal points move within their occupied
sectors, keeping their order and the external points. -/
theorem tna_image_stable {S S' : Finset P} (hn : 5 < S.card) (hcard : S'.card = S.card)
    (hS : IsValid S) (hR : IsReady S) (hS' : IsValid S') (hR' : IsReady S')
    (hE : extPts S' = extPts S)
    (hg : ∃ g, IsOrderIso S S' g ∧ (∀ x ∈ extPts S, g x = x) ∧
      ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x)) :
    (intPts S').image (target S') = (intPts S).image (target S) := by
  obtain ⟨g, hg, hgE, hgs⟩ := hg
  obtain ⟨τ, hτ⟩ := tre_exists_targetMap hn hS hR
  obtain ⟨τ₂, hτ₂, hcomp⟩ := tre_targetMap_transport hn hcard hS hR hS' hR' hE hg hgE hgs hτ
  have hint : intPts S' = (intPts S).image g := by
    ext y
    simp only [Finset.mem_image, tna_mem_int, hE]
    constructor
    · rintro ⟨hy, hyE⟩
      obtain ⟨x, hx, rfl⟩ := hg.1.2.2 (Finset.mem_coe.2 hy)
      refine ⟨x, ⟨Finset.mem_coe.1 hx, fun hxE => hyE ?_⟩, rfl⟩
      rw [hgE x hxE]
      exact hxE
    · rintro ⟨x, ⟨hx, hxE⟩, rfl⟩
      refine ⟨Finset.mem_coe.1 (hg.1.1 (Finset.mem_coe.2 hx)), fun hgx => hxE ?_⟩
      have hgxS : g x ∈ S := (Finset.mem_filter.1 hgx).1
      have h1 : g (g x) = g x := hgE _ hgx
      have h2 := hg.1.2.1 (Finset.mem_coe.2 hgxS) (Finset.mem_coe.2 hx) h1
      rw [← h2]
      exact hgx
  rw [hint, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  have hx' : x ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
  show target S' (g x) = target S x
  rw [ft_target_eq hS' hτ₂ (g x) (Finset.mem_coe.1 (hg.1.1 (Finset.mem_coe.2 hx'))), hcomp x hx',
    ft_target_eq hS hτ x hx']

/-- Proposition 4.1.22: the points of the tentative finish set are analogous in
`E(S) ∪ tentativeFinish S`. -/
theorem tna_tentative_analogous {S : Finset P} (hn : 5 < S.card) (hS : IsValid S)
    (hR : IsReady S) :
    ∀ x ∈ tentativeFinish S, ∀ y ∈ tentativeFinish S,
      mu (extPts S ∪ tentativeFinish S) x = mu (extPts S ∪ tentativeFinish S) y := by
  intro x hx y hy
  by_cases h1 : ∃ C, IsAnalogyClass (extPts S ∪ principalReloc S) C ∧ principalReloc S ⊂ C
  · have e : tentativeFinish S = principalReloc S := by
      unfold tentativeFinish
      rw [ite_eq_left h1]
    rw [e] at hx hy ⊢
    obtain ⟨C, ⟨z, -, rfl⟩, hsub⟩ := h1
    have hx' := Finset.mem_filter.1 (hsub.1 hx)
    have hy' := Finset.mem_filter.1 (hsub.1 hy)
    rw [hx'.2, hy'.2]
  · by_cases h2 : IsRelocation S ((intPts S).image (target S))
    · have e : tentativeFinish S = (intPts S).image (target S) := by
        unfold tentativeFinish
        rw [ite_eq_right h1, ite_eq_left h2]
      rw [e] at hx hy ⊢
      exact tta_target_analogous hn hS hR h1 h2 x hx y hy
    · have e : tentativeFinish S = principalReloc S := by
        unfold tentativeFinish
        rw [ite_eq_right h1, ite_eq_right h2]
      rw [e] at hx hy ⊢
      exact tta_principal_analogous hn hS hR x hx y hy

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
