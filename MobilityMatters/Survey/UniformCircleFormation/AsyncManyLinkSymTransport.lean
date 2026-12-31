module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMeanCases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FstSumReflect

@[expose] public section

/-!
# A symmetric target correspondence survives one standard Valid link

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (pp. 66–67), with the third and fourth
cases of the point-target correspondence (pp. 25–26).

`A` and `B` lie on `SEC`, so they are not Ready and `primeSet S = S`. The target map of a
symmetric set on `SEC` is the mean-angle map `symMeanTarget` (regular polygon phased by the
mean clockwise angle at a point). A non-walker `x` swapped with its mirror image `y` by a shared
axis has the same angle sum in `A` and `B` (`symTransport_anchor_sum`: twice the sum is
`n·cw(x,y) + 2π·#{z past y}`, and the count is preserved by `hg.order`). Hence the two mean
polygons coincide and the order isomorphism `manyLinkMap` transports the targets.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–67 (symmetric targets) | `many_link_symmetric_targetMap` | PROVED |
| angle sum at a mirrored non-walker is preserved | `symTransport_anchor_sum` | PROVED |
| assembly from the mean-angle contracts | `symTransport_fromMean` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If an injective map `f` preserves `S` and satisfies `cw c x (f z) = cw c z y` for all `z ∈ S`, then twice the clockwise-angle sum from `x` equals `|S|·cw c x y` plus `2π` times the number of `z ∈ S` with `cw c x y < cw c x z`. Thin application of the shared `ucf_cw_sum_reflect` (`Shared/FstSumReflect.lean`). -/
private theorem symTransport_sum_reflect (S : Finset P) (c x y : P) (f : P → P)
    (hf : Function.Injective f) (hfS : S.image f = S)
    (hrev : ∀ z ∈ S, cw c x (f z) = cw c z y) :
    2 * (∑ z ∈ S, cw c x z) =
      (S.card : ℝ) * cw c x y +
        ((S.filter fun z => cw c x y < cw c x z).card : ℝ) * (2 * Real.pi) :=
  ucf_cw_sum_reflect S c x y f hf hfS hrev

/-- For a valid `A` on `SEC` with an axis, the many-link radial and relocation facts give a non-walker `x ∈ A \ stdWalker A` whose clockwise-angle sum about the centre is the same in `B` as in `A`. -/
theorem symTransport_anchor_sum {A B : Finset P} (hAv : IsValid A)
    (hsec : ∀ z ∈ A, OnSEC A z) (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (ha : HasAxis A) :
    ∃ x ∈ A \ stdWalker A, (∑ z ∈ B, cw (center B) x z) = ∑ z ∈ A, cw (center A) x z := by
  classical
  obtain ⟨v, vne, hvA⟩ := ha
  have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 vne
  let c := center A
  let F := mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)
  have hF : F.toLocal = reflect c v := funext (mlgRef_reflect hs)
  have hFA : A.image F.toLocal = A := by rw [hF]; exact hvA
  have hFB : B.image F.toLocal = B := by
    rw [hF]
    dsimp [c]
    rw [← hg.center_eq]
    exact (hg.axes v ⟨vne, hvA⟩).2
  obtain ⟨w, hw, hW⟩ := hm.movable.1
  have hsub : stdWalker A ⊆ A := Finset.filter_subset _ _
  have hne : (A \ stdWalker A).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro h
    exact hm.movable.2.1 (Finset.Subset.antisymm hsub h)
  obtain ⟨x, hx⟩ := hne
  let y := F.toLocal x
  have hAx : x ∈ A := Finset.sdiff_subset hx
  have hAy : y ∈ A := by
    rw [← hFA]
    exact Finset.mem_image_of_mem _ hAx
  have hmu := mu_frame F ⟨x, hAx⟩ hAv.2.1 hAx
  rw [hFA] at hmu
  have hy : y ∈ A \ stdWalker A := by
    apply Finset.mem_sdiff.2
    refine ⟨hAy, ?_⟩
    intro h
    rw [hW, analogyClass, Finset.mem_filter] at h
    exact (Finset.mem_sdiff.1 hx).2 (by rw [hW, analogyClass]; exact Finset.mem_filter.2 ⟨hAx, hmu.symm.trans h.2⟩)
  have hcard : B.card = A.card :=
    (Finset.card_nbij (manyLinkMap A) hg.order.1.mapsTo hg.order.1.injOn hg.order.1.surjOn).symm
  have hfix : ∀ z ∈ A \ stdWalker A, manyLinkMap A z = z := by
    intro z hz
    simp [manyLinkMap, (Finset.mem_sdiff.1 hz).2]
  have hBx : x ∈ B := by
    have h := hg.order.1.mapsTo hAx
    rw [Finset.mem_coe, hfix x hx] at h
    exact h
  have hBy : y ∈ B := by
    have h := hg.order.1.mapsTo hAy
    rw [Finset.mem_coe, hfix y hy] at h
    exact h
  have hcounts := mlg_count_eq hg.order hAv.2.1 hg.valid.2.1 hcard hAx hAy (hfix x hx) (hfix y hy)
  rw [hg.center_eq] at hcounts
  have hfilter :
      (B.filter fun z => cw c x y < cw c x z).card = (A.filter fun z => cw c x y < cw c x z).card := by
    have hA := Finset.card_filter_add_card_filter_not (s := A) (fun z => cw c x z ≤ cw c x y)
    have hB := Finset.card_filter_add_card_filter_not (s := B) (fun z => cw c x z ≤ cw c x y)
    simp only [not_le] at hA hB
    change (B.filter fun z => cw c x z ≤ cw c x y).card =
      (A.filter fun z => cw c x z ≤ cw c x y).card at hcounts
    omega
  have hFc : F.toLocal c = c := mlgFrame_center _ _ _
  have hFy : F.toLocal y = x := by
    dsimp only [y]
    rw [hF, ucf_reflect_reflect _ _ _ hs]
  have hsum (S : Finset P) (hS : IsValid S) (hSon : ∀ z ∈ S, OnSEC S z)
      (hc : center S = c) (hFS : S.image F.toLocal = S) (hyS : y ∈ S) :
      2 * (∑ z ∈ S, cw c x z) =
        (S.card : ℝ) * cw c x y + ((S.filter fun z => cw c x y < cw c x z).card : ℝ) * (2 * Real.pi) := by
    have hne : ∀ z ∈ S, z ≠ c := by
      intro z hz e
      have h := hSon z hz
      unfold OnSEC at h
      rw [hc, e, dist_self] at h
      exact (ft_radius_pos hS).ne' h.symm
    apply symTransport_sum_reflect S c x y F.toLocal (frame_injective F) hFS
    intro z hz
    have h := frame_cw F c y z (hne y hyS) (hne z hz)
    have hFd : ¬ 0 < F.R.det := mlgRef_det hs rfl
    rw [hFc, hFy, ite_eq_right hFd] at h
    exact h
  refine ⟨x, hx, ?_⟩
  have hA := hsum A hAv hsec rfl hFA hAy
  have hB := hsum B hg.valid hg.onSEC hg.center_eq hFB hBy
  rw [hcard, hfilter] at hB
  rw [hg.center_eq]
  linarith

/-- Assembly for the proposed split, checked independently of the geometric target contracts. -/
theorem symTransport_fromMean
    (hOrder : ∀ {S : Finset P}, IsValid S → (∀ z ∈ S, OnSEC S z) →
      ∀ x ∈ S, IsOrderIso S
        ((Finset.range S.card).image (polyVertex (center S) (radius S) (symMeanPhase S x) S.card))
        (symMeanTarget S))
    (hMap : ∀ {S : Finset P}, IsValid S → (∀ z ∈ S, OnSEC S z) →
      HasAxis S → IsTargetMap S (symMeanTarget S))
    (hUnique : ∀ {S : Finset P}, IsValid S → HasAxis (primeSet S) →
      ∀ {τ : P → P}, IsTargetMap S τ → ∀ z ∈ S, target S z = τ z)
    {n : ℕ} {A B : Finset P} (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B) (ha : HasAxis A) :
    ∃ τ, IsTargetMap B τ ∧ B.image τ = A.image (target A) ∧
      ∀ z ∈ A \ stdWalker A, τ z = target A z := by
  classical
  obtain ⟨-, hAv, hsec, -, -⟩ := h
  obtain ⟨x, hx, hsum⟩ := symTransport_anchor_sum hAv hsec hm hg ha
  have hcard : B.card = A.card :=
    (Finset.card_nbij (manyLinkMap A) hg.order.1.mapsTo hg.order.1.injOn hg.order.1.surjOn).symm
  have hfix : ∀ z ∈ A \ stdWalker A, manyLinkMap A z = z := by
    intro z hz
    simp [manyLinkMap, (Finset.mem_sdiff.1 hz).2]
  have hAx : x ∈ A := Finset.sdiff_subset hx
  have hBx : x ∈ B := by
    have hmem := hg.order.1.mapsTo hAx
    rw [Finset.mem_coe, hfix x hx] at hmem
    exact hmem
  have hphase : symMeanPhase B x = symMeanPhase A x := by
    unfold symMeanPhase
    rw [hsum, hg.center_eq, hcard]
  have hAord := hOrder hAv hsec x hAx
  have hBord := hOrder hg.valid hg.onSEC x hBx
  rw [hphase, hg.center_eq, hg.radius_eq, hcard] at hBord
  have hAnchor : symMeanTarget B x = symMeanTarget A x := by
    unfold symMeanTarget
    rw [hphase, hg.center_eq, hg.radius_eq, hcard]
  have hAgree : ∀ z ∈ A, symMeanTarget B (manyLinkMap A z) = symMeanTarget A z := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := mlg_seq_surj hAv.2.1 hAx hz
    rw [mlg_seq_iso hg.order hAx, hfix x hx, mlg_seq_iso hBord hBx, mlg_seq_iso hAord hAx, hAnchor]
  obtain ⟨v, hv⟩ := ha
  have hchosen : ∀ z ∈ A, target A z = symMeanTarget A z := by
    apply hUnique hAv (τ := symMeanTarget A)
    · rw [primeSet_eq_of_onSEC hAv hsec]
      exact ⟨v, hv⟩
    · exact hMap hAv hsec ⟨v, hv⟩
  have hImage : A.image (manyLinkMap A) = B := by
    ext y
    constructor
    · rintro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact hg.order.1.mapsTo hz
    · intro hy
      obtain ⟨z, hz, he⟩ := hg.order.1.surjOn hy
      exact Finset.mem_image.2 ⟨z, hz, he⟩
  refine ⟨symMeanTarget B, hMap hg.valid hg.onSEC ⟨v, hg.axes v hv⟩, ?_, ?_⟩
  · calc
      B.image (symMeanTarget B) = (A.image (manyLinkMap A)).image (symMeanTarget B) :=
        congrArg (fun S => S.image (symMeanTarget B)) hImage.symm
      _ = A.image (target A) := by
        rw [Finset.image_image]
        exact Finset.image_congr (fun z hz => (hAgree z hz).trans (hchosen z hz).symm)
  · intro z hz
    have he := hAgree z (Finset.sdiff_subset hz)
    rw [hfix z hz] at he
    exact he.trans (hchosen z (Finset.sdiff_subset hz)).symm

/-- Lemma 5.3.11 (symmetric case): for `n > 5`, a valid chain link `A → B` with many-link radial and relocation facts and an axis for `A` yields a target map `τ` of `B` with `B.image τ = A.image (target A)` that agrees with `target A` on the non-walkers of `A`. -/
theorem many_link_symmetric_targetMap {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (ha : HasAxis A) :
    ∃ τ, IsTargetMap B τ ∧ B.image τ = A.image (target A) ∧
      ∀ x ∈ A \ stdWalker A, τ x = target A x := by
  exact symTransport_fromMean (fun hS hsec x hx => symMeanTarget_order hS hsec hx)
    (fun hS hsec ha' => symMeanTarget_isTargetMap hS hsec ha')
    (fun hS ha' => target_eq_of_isTargetMap_axis hS ha') h hm hg ha

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
