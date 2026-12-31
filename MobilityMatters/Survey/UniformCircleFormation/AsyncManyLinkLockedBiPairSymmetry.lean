module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Flocchini2017Uniform, finish-set definition (p. 30) and Lemma 5.3.12 (p. 69)

| Source | Lean name | Status |
| --- | --- | --- |
| Bi-aperiodic finish-set uniqueness | `mllb_antipodal_relocation_symmetry` | PROVED |

UCF ASYNC (#1051): classify an antipodal relocation's swapping symmetry
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem mllb_antipodal_relocation_symmetry {S R : Finset P} (hS : IsValid S)
    (hrel : IsRelocation S R) (hcard : R.card = 2)
    (hanti : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Antipodal S x y)
    (hclass : IsAnalogyClass (extPts S ∪ R) R) :
    (extPts S).image (antipode S) = extPts S ∨
      ∃ F : Frame, F.scale = 1 ∧ F.toLocal (center S) = center S ∧ ¬ 0 < F.R.det ∧
        (extPts S).image F.toLocal = extPts S ∧
        ∀ x ∈ R, F.toLocal x = antipode S x := by
  classical
  let T := extPts S ∪ R
  have hvalid : IsValid T ∧ ∀ z ∈ T, OnSEC T z := std_relocation_valid hS hrel
  obtain ⟨hTv, hTon⟩ := hvalid
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  obtain ⟨f, hf, hRf⟩ := hrel
  have hon : ∀ z ∈ T, OnSEC S z := by
    simpa only [T, hRf] using (fc_union_onSEC hf)
  have hc : center T = center S :=
    (ft_center_radius hSn (show extPts S ⊆ T from Finset.subset_union_left) hon).1
  have hdisj : Disjoint (extPts S) R := by
    rw [hRf, Finset.disjoint_left]
    intro e he he'
    obtain ⟨q, hq, hfe⟩ := Finset.mem_image.1 he'
    rcases (hf.2 q hq).2 with h | h
    · have h' := h e he
      rw [hfe] at h'
      exact lt_irrefl _ h'
    · have h' := h e he
      rw [hfe, fc_cw_self] at h'
      linarith [(fc_cw_mem (center S) e q).1]
  obtain ⟨x, hx⟩ : R.Nonempty := Finset.card_pos.1 (by omega)
  have herase : (R.erase x).Nonempty := by
    have he := Finset.card_erase_of_mem hx
    exact Finset.card_pos.1 (by omega)
  obtain ⟨y, hye⟩ := herase
  have hy : y ∈ R := Finset.mem_of_mem_erase hye
  have hyx : y ≠ x := Finset.ne_of_mem_erase hye
  have hxy : x ≠ y := fun h => hyx h.symm
  have hxT : x ∈ T := Finset.mem_union_right _ hx
  have hyT : y ∈ T := Finset.mem_union_right _ hy
  have hTn : T.Nonempty := ⟨x, hxT⟩
  obtain ⟨w, hw, hRclass⟩ := hclass
  change w ∈ T at hw
  change R = analogyClass T w at hRclass
  have hmu : ∀ z ∈ R, mu T z = mu T w := by
    intro z hz
    rw [hRclass] at hz
    unfold analogyClass at hz
    exact (Finset.mem_filter.1 hz).2
  obtain ⟨F, hFT, hFx⟩ := mlg_iso hTv hTon hxT hyT ((hmu x hx).trans (hmu y hy).symm)
  have hFc : F.toLocal (center S) = center S := by
    have h := center_frame F hTn
    rw [hFT, hc] at h
    exact h.symm
  have hscale : F.scale = 1 := by
    have h := radius_frame F hTn
    rw [hFT] at h
    exact mul_right_cancel₀ (ft_radius_pos hTv).ne' (by simpa only [one_mul] using h.symm)
  have hFR : R.image F.toLocal = R := by
    have hmuF := mu_frame F hTn hTv.2.1 hw
    rw [hFT] at hmuF
    have h := analogyClass_frame F hTn hTv.2.1 hw
    rw [hFT] at h
    have he : analogyClass T (F.toLocal w) = analogyClass T w := by
      unfold analogyClass
      rw [hmuF]
    rw [hRclass, ← h, he]
  have hE : T \ R = extPts S := by
    ext z
    simp only [T, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hz, hn⟩
      exact hz.resolve_right hn
    · intro hz
      exact ⟨Or.inl hz, fun hzR => (Finset.disjoint_left.1 hdisj) hz hzR⟩
  have hFE : (extPts S).image F.toLocal = extPts S := by
    rw [← hE, Finset.image_sdiff _ _ (frame_injective F), hFT, hFR]
  have hap : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → antipode S a = b := by
    intro a ha b hb hab
    unfold antipode
    rw [(hanti a ha b hb hab).2.2] <;> abel
  have hswap : ∀ z ∈ R, F.toLocal z = antipode S z := by
    intro z hz
    by_cases hzx : z = x
    · subst z
      exact hFx.trans (hap x hx y hy hxy).symm
    · have hxz : x ≠ z := fun h => hzx h.symm
      have hzy : z = y := (hap x hx z hz hxz).symm.trans (hap x hx y hy hxy)
      subst z
      have hFyR : F.toLocal y ∈ R := by
        rw [← hFR]
        exact Finset.mem_image_of_mem _ hy
      have hyF : y ≠ F.toLocal y := fun h =>
        hyx (frame_injective F (h.symm.trans hFx.symm))
      exact (hap y hy (F.toLocal y) hFyR hyF).symm
  by_cases hdet : 0 < F.R.det
  · left
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
    have hm : M.transpose * M = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
    let H := mlgFrame (center S) M hm
    have hHdet : 0 < H.R.det := by
      change 0 < M.det
      norm_num [M, Matrix.det_fin_two_of]
    have hHc : H.toLocal (center S) = center S := mlgFrame_center _ _ _
    have hH : ∀ z : P, H.toLocal z = antipode S z := by
      intro z
      change (mlgFrame (center S) M hm).toLocal z = antipode S z
      apply mlg_pt_ext
      · rw [mlgFrame_apply0]
        norm_num [M, antipode, PiLp.sub_apply] <;> ring
      · rw [mlgFrame_apply1]
        norm_num [M, antipode, PiLp.sub_apply] <;> ring
    have hHx : H.toLocal x = F.toLocal x := (hH x).trans (hswap x hx).symm
    have hxc := fc_sec_ne (ft_radius_pos hS) (hon x hxT)
    have heq : ∀ z ∈ extPts S, F.toLocal z = antipode S z := by
      intro z hz
      have hzc := fc_sec_ne (ft_radius_pos hS) (fc_ext_mem hz).2
      have h1 := frame_cw F (center S) x z hxc hzc
      have h2 := frame_cw H (center S) x z hxc hzc
      rw [hFc, if_pos hdet] at h1
      rw [hHc, hHx, if_pos hHdet] at h2
      have hnorm (K : Frame) (hk : K.scale = 1)
          (hKc : K.toLocal (center S) = center S) :
          ‖K.toLocal z - center S‖ = ‖z - center S‖ := by
        calc
          ‖K.toLocal z - center S‖ =
              dist (K.toLocal z) (K.toLocal (center S)) := by rw [hKc, dist_eq_norm]
          _ = ‖z - center S‖ := by rw [frame_dist, hk, one_mul, dist_eq_norm]
      exact (mlg_eq_of_cw ((hnorm F hscale hFc).trans (hnorm H rfl hHc).symm)
        (h1.trans h2.symm)).trans (hH z)
    calc
      (extPts S).image (antipode S) = (extPts S).image F.toLocal := by
        apply Finset.image_congr
        intro z hz
        exact (heq z (Finset.mem_coe.1 hz)).symm
      _ = extPts S := hFE
  · exact Or.inr ⟨F, hscale, hFc, hdet, hFE, hswap⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
