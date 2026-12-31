module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Symmetric unlocked link: the intermediate set keeps an axis

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (pp. 66-67), Proposition 4.1.22. Subtask of #1058.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 66 (S' symmetric) | `many_link_symmetric_middle_axis` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_symmetric_middle_axis {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A) :
    HasAxis (primeSet (manyLinkMiddle A)) := by
  classical
  obtain ⟨-, hAv, -, -, -⟩ := h
  obtain ⟨v, hv, hAx⟩ := ha
  have hs : dot v v ≠ 0 := by
    rw [← inner_eq_dot]
    exact inner_self_ne_zero.2 hv
  let F := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)
  have hFe : F.toLocal = reflect (center A) v := funext (mlgRef_reflect hs)
  have hFA : A.image F.toLocal = A := by
    rw [hFe]
    exact hAx
  have hne : A.Nonempty := Finset.card_pos.1 (by have := hAv.1; omega)
  have hC := hAv.2.1
  obtain ⟨w, hw, hWw⟩ := hm.movable.1
  have hW : (stdWalker A).image F.toLocal = stdWalker A := by
    have hmu := mu_frame F hne hC hw
    rw [hFA] at hmu
    have hclass := analogyClass_frame F hne hC hw
    rw [hFA] at hclass
    have he : analogyClass A (F.toLocal w) = analogyClass A w := by
      unfold analogyClass
      rw [hmu]
    rw [hWw, ← hclass, he]
  have hanti : ∀ z, antiFoot A (F.toLocal z) = F.toLocal (antiFoot A z) := by
    intro z
    have he := antiFoot_frame F hne z
    rwa [hFA] at he
  have hM : (manyLinkMiddle A).image F.toLocal = manyLinkMiddle A := by
    have hI : ((stdWalker A).image (antiFoot A)).image F.toLocal =
        ((stdWalker A).image F.toLocal).image (antiFoot A) := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro z _
      simp only [Function.comp, hanti]
    unfold manyLinkMiddle
    rw [Finset.image_union, hI, hW]
    congr 1
    rw [Finset.image_sdiff _ _ (frame_injective F), hFA, hW]
  have hMne : (manyLinkMiddle A).Nonempty :=
    Finset.card_pos.1 (by rw [hm.card_eq]; have := hAv.1; omega)
  have hE : (extPts (manyLinkMiddle A)).image F.toLocal = extPts (manyLinkMiddle A) := by
    have he := extPts_frame F hMne
    rw [hM] at he
    exact he.symm
  have hR : (principalReloc (manyLinkMiddle A)).image F.toLocal =
      principalReloc (manyLinkMiddle A) := by
    have he := std_principalReloc_frame F hm.valid
    rw [hM] at he
    exact he.symm
  have hTon : ∀ t ∈ extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A),
      OnSEC (manyLinkMiddle A) t := by
    obtain ⟨f, hf, he⟩ := hp.1
    rw [he]
    exact fc_union_onSEC hf
  have hTc : center (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) =
      center (manyLinkMiddle A) :=
    (ft_center_radius hMne Finset.subset_union_left hTon).1
  unfold primeSet
  rw [if_pos hm.ready]
  refine ⟨v, hv, ?_⟩
  rw [hTc, hm.center_eq, ← hFe, Finset.image_union, hE, hR]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
