module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousEntry

@[expose] public section

/-!
# Shared: disk and rays during a radial cautious move

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.3, 5.3.8–5.3.9 | `cautious_radial_disk_shared` | PROVED |

Cleanup of task #7057: the proof previously proved as `cautious_radial_disk` in
`AsyncCircleCautiousDisk`. That name stays as a thin application. The other two files
with this signature, `AsyncCircleCautiousGeometry` and `AsyncCircleCautiousJob`, already
use `cautious_radial_disk` rather than restating the proof. No survey claim.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Radial motion on the entry tracks fixes the smallest enclosing disk, the feet and the rays. -/
theorem cautious_radial_disk_shared {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) (a b : Fin n → P) (dir : Bool) (movers : Finset (Fin n))
    (hai : Function.Injective a)
    (hjob : cautiousJob W Fs (Finset.univ.image a) = some (dir, movers.image a))
    (htrack : ∀ i, b i ∈ cautiousTrack (Finset.univ.image a) a dir movers i) :
    let I := Finset.univ.image a
    let S := Finset.univ.image b
    center S = center I ∧ radius S = radius I ∧
      (∀ i ∈ movers, foot S (b i) = foot I (a i) ∧ antiFoot S (b i) = antiFoot I (a i)) ∧
      (∀ i ∉ movers, b i = a i) ∧
      ¬ IsCentral S ∧ ¬ IsHalfDisk S ∧ ¬ IsCoRadial S ∧
      (∀ i j, i ≠ j → ¬ SameRay ℝ (b i - center S) (b j - center S)) ∧
      Function.Injective b ∧
      (∀ i, ∃ t : ℝ, 0 < t ∧ b i - center I = t • (a i - center I)) ∧
      (∀ i, radius I / 3 ≤ dist (b i) (center I) ∧ dist (b i) (center I) ≤ radius I) := by
  dsimp only
  set I := Finset.univ.image a with hI
  set S := Finset.univ.image b with hS
  have hcardI : I.card = n := by
    rw [hI, Finset.card_image_of_injective _ hai, Finset.card_univ, Fintype.card_fin]
  obtain ⟨-, -, hCen, hHD, hCR, hno, hcase⟩ := cautious_job_cases hn hR hcardI hjob
  have haI : ∀ i, a i ∈ I := fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hbS : ∀ i, b i ∈ S := fun i => Finset.mem_image_of_mem b (Finset.mem_univ i)
  have hIn : I.Nonempty := ⟨a ⟨0, by omega⟩, haI _⟩
  have hSn : S.Nonempty := ⟨b ⟨0, by omega⟩, hbS _⟩
  have hr : 0 < radius I :=
    radius_pos (haI ⟨0, by omega⟩) (haI ⟨1, by omega⟩) (fun h => by
      have := hai h
      simp at this)
  have hnec : ∀ x ∈ I, x ≠ center I := fun x hx h =>
    hCen (by unfold IsCentral; rw [← h]; exact hx)
  have hd : ∀ i, radius I / 3 ≤ dist (a i) (center I) ∧ dist (a i) (center I) ≤ radius I :=
    fun i => ⟨not_lt.1 (hno (a i) (haI i)), (isSED_center hIn).1 (a i) (haI i)⟩
  -- points that do not move
  have hbfix : ∀ i ∉ movers, b i = a i := by
    intro i hm
    have h := htrack i
    unfold cautiousTrack at h
    simp only [hm, ↓reduceIte, segment_same, Set.mem_singleton_iff] at h
    exact h
  -- every point moves on its own ray, within the annulus
  have hseg : ∀ i, ∃ t : ℝ, 0 < t ∧ b i - center I = t • (a i - center I) ∧
      radius I / 3 ≤ t * dist (a i) (center I) ∧ t * dist (a i) (center I) ≤ radius I := by
    intro i
    obtain ⟨hd1, hd2⟩ := hd i
    have hdpos : 0 < dist (a i) (center I) := by linarith
    by_cases hm : i ∈ movers
    · have hti := htrack i
      unfold cautiousTrack at hti
      simp only [hm, ↓reduceIte] at hti
      obtain ⟨k, hk, hkd1, hkd2, he⟩ : ∃ k : ℝ, 0 < k ∧ radius I / 3 ≤ k * dist (a i) (center I) ∧
          k * dist (a i) (center I) ≤ radius I ∧
          cautiousEndpoint I dir (a i) = center I + k • (a i - center I) := by
        unfold cautiousEndpoint foot antiFoot
        cases dir
        · refine ⟨radius I / 3 / dist (a i) (center I), by positivity, ?_, ?_, by simp⟩
          · rw [div_mul_cancel₀ _ hdpos.ne']
          · rw [div_mul_cancel₀ _ hdpos.ne']; linarith
        · refine ⟨radius I / dist (a i) (center I), by positivity, ?_, ?_, by simp⟩
          · rw [div_mul_cancel₀ _ hdpos.ne']; linarith
          · rw [div_mul_cancel₀ _ hdpos.ne']
      rw [he] at hti
      obtain ⟨p, q, hp, hq, hpq, hbi⟩ := hti
      obtain rfl : p = 1 - q := by linarith
      refine ⟨1 - q + q * k, ?_, ?_, ?_, ?_⟩
      · rcases eq_or_lt_of_le hq with h | h
        · rw [← h]; norm_num
        · have := mul_pos h hk; linarith
      · rw [← hbi]; module
      · have := add_nonneg (mul_nonneg hp (sub_nonneg.2 hd1)) (mul_nonneg hq (sub_nonneg.2 hkd1))
        nlinarith [this]
      · have := add_nonneg (mul_nonneg hp (sub_nonneg.2 hd2)) (mul_nonneg hq (sub_nonneg.2 hkd2))
        nlinarith [this]
    · refine ⟨1, one_pos, by rw [hbfix i hm, one_smul], by linarith, by linarith⟩
  have hdistb : ∀ i, radius I / 3 ≤ dist (b i) (center I) ∧ dist (b i) (center I) ≤ radius I := by
    intro i
    obtain ⟨t, ht, hbt, h1, h2⟩ := hseg i
    rw [dist_eq_norm, hbt, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
    exact ⟨h1, h2⟩
  have hcover : ∀ x ∈ S, dist x (center I) ≤ radius I := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hdistb i).2
  -- the smallest enclosing disk is unchanged
  have hSED : IsSED S (center I) (radius I) := by
    rcases hcase with ⟨rfl, hM, hV, hW, hsubW⟩ | ⟨rfl, -, -⟩
    · -- inward walkers
      have hwf := hR.walker_foot I hcardI hV hW
      have hFv := std_footSet_valid hV
      have hon : ∀ t ∈ footSet I, OnSEC I t := by
        intro t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
        exact ft_foot_onSEC hr.le (hnec x hx)
      have hEF : extPts I ⊆ footSet I := by
        intro e he
        obtain ⟨heI, heo⟩ := fc_ext_mem he
        refine Finset.mem_image.2 ⟨e, heI, ?_⟩
        unfold foot
        rw [show dist e (center I) = radius I from heo, div_self hr.ne', one_smul]
        abel
      have hcrF := ft_center_radius hIn hEF hon
      have hFW : IsWaiting (footSet I) := ft_waiting hr hon hcrF
      have hcardF : (footSet I).card = n := by
        rw [footSet, Finset.card_image_of_injOn, hcardI]
        intro x hx y hy hxy
        by_contra hne
        apply hCR
        refine ⟨x, hx, y, hy, hne, ?_⟩
        have e1 : foot I x - center I = foot I y - center I := by
          have : foot I x = foot I y := hxy
          rw [this]
        rw [ft_foot_sub, ft_foot_sub] at e1
        exact Or.inr (Or.inr ⟨_, _, div_pos hr (dist_pos.2 (hnec x hx)),
          div_pos hr (dist_pos.2 (hnec y hy)), e1⟩)
      by_cases hnum : numClasses (footSet I) = 1
      · have hW0 := hR.walker_none (footSet I) hcardF hFv.1 hFW hnum
        have hmov0 : ∀ i, i ∉ movers := by
          intro i hm
          have h1 : a i ∈ W I := by rw [← hM]; exact Finset.mem_image_of_mem a hm
          rw [hwf, hW0] at h1
          simp at h1
        have hba : b = a := funext fun i => hbfix i (hmov0 i)
        rw [hS, hba]
        exact isSED_center hIn
      · have hFn : (footSet I).Nonempty := hIn.image (foot I)
        have hpos : 0 < numClasses (footSet I) := Finset.card_pos.2 (hFn.image _)
        obtain ⟨⟨x0, -, hC⟩, hCne, hcen, hrad⟩ :=
          hR.walker_movable (footSet I) hcardF hFv.1 hFW hFv.2 (by omega)
        have hCsub : W (footSet I) ⊆ footSet I := by
          rw [hC]; exact Finset.filter_subset _ _
        have hdiff : (footSet I \ W (footSet I)).Nonempty :=
          Finset.sdiff_nonempty.2 fun h => hCne (Finset.Subset.antisymm hCsub h)
        have hSEDd : IsSED (footSet I \ W (footSet I)) (center I) (radius I) := by
          have := isSED_center hdiff
          rw [hcen, hrad, hcrF.1, hcrF.2] at this
          exact this
        have hsub : footSet I \ W (footSet I) ⊆ S := by
          intro y hy
          obtain ⟨hyF, hyC⟩ := Finset.mem_sdiff.1 hy
          obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.1 hyF
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxI
          have hi : i ∉ movers := by
            intro hm
            have h1 : a i ∈ W I := by rw [← hM]; exact Finset.mem_image_of_mem a hm
            rw [hwf] at h1
            simp only [Finset.mem_filter] at h1
            exact hyC h1.2
          have hext : OnSEC I (a i) := by
            by_contra h
            have h1 : a i ∈ intPts I := by
              simp only [intPts, Finset.mem_filter]
              exact ⟨haI i, h⟩
            have h2 := hsubW h1
            rw [← hM] at h2
            obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h2
            rw [hai hji] at hj
            exact hi hj
          have hfoot : foot I (a i) = a i := by
            unfold foot
            rw [show dist (a i) (center I) = radius I from hext, div_self hr.ne', one_smul]
            abel
          rw [hfoot, ← hbfix i hi]
          exact hbS i
        exact ⟨hcover, fun c' ρ' hcov => hSEDd.2 c' ρ' fun x hx => hcov x (hsub hx)⟩
    · -- outward: external points stay
      refine ft_sed_super hIn ?_ hcover
      intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (fc_ext_mem he).1
      by_cases hm : i ∈ movers
      · have hfoot : foot I (a i) = a i := by
          unfold foot
          rw [show dist (a i) (center I) = radius I from (fc_ext_mem he).2, div_self hr.ne',
            one_smul]
          abel
        have h := htrack i
        unfold cautiousTrack cautiousEndpoint at h
        simp [hm, hfoot] at h
        rw [← h]
        exact hbS i
      · rw [← hbfix i hm]
        exact hbS i
  have hcr := isSED_unique (isSED_center hSn) hSED
  -- rays are kept
  have hray : ∀ i j, i ≠ j → ¬ SameRay ℝ (b i - center S) (b j - center S) := by
    intro i j hij hsr
    rw [hcr.1] at hsr
    obtain ⟨s, hs, hbs, -, -⟩ := hseg i
    obtain ⟨t, ht, hbt, -, -⟩ := hseg j
    rw [hbs, hbt] at hsr
    have h2 := (hsr.pos_smul_left (inv_pos.2 hs)).pos_smul_right (inv_pos.2 ht)
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', inv_mul_cancel₀ ht.ne', one_smul,
      one_smul] at h2
    exact hCR ⟨a i, haI i, a j, haI j, fun h => hij (hai h), h2⟩
  have hinjb : Function.Injective b := by
    intro i j h
    by_contra hij
    exact hray i j hij (by rw [h])
  refine ⟨hcr.1, hcr.2, ?_, hbfix, ?_, ?_, ?_, hray, hinjb,
    fun i => by obtain ⟨t, ht, hbt, -, -⟩ := hseg i; exact ⟨t, ht, hbt⟩, hdistb⟩
  · intro i _
    obtain ⟨t, ht, hbt, -, -⟩ := hseg i
    have hdpos : 0 < dist (a i) (center I) := by linarith [(hd i).1]
    have hdb : dist (b i) (center S) = t * dist (a i) (center I) := by
      rw [hcr.1, dist_eq_norm, hbt, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm]
    unfold foot antiFoot
    rw [hdb, hcr.1, hcr.2, hbt, smul_smul, smul_smul]
    constructor
    · rw [div_mul_eq_mul_div, mul_comm t (dist (a i) (center I)), mul_div_mul_right _ _ ht.ne']
    · rw [div_mul_eq_mul_div, mul_comm t (dist (a i) (center I)), mul_div_mul_right _ _ ht.ne']
  · intro hcen
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hcen
    have := (hdistb i).1
    rw [hi, hcr.1, dist_self] at this
    linarith
  · rintro ⟨v, hv0, hv⟩
    apply hHD
    refine ⟨v, hv0, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t, ht, hbt, -, -⟩ := hseg i
    have h1 := hv (b i) (hbS i)
    rw [hcr.1, hbt, ft_cross_smul] at h1
    by_contra hpos
    have := mul_pos ht (not_le.1 hpos)
    linarith
  · rintro ⟨x, hx, y, hy, hne, hxy⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact hray i j (fun h => hne (by rw [h])) hxy


end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
