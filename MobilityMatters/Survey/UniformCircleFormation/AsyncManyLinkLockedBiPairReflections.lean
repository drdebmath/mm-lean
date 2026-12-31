module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Flocchini2017Uniform, finish-set definition (p. 30) and Lemma 5.3.12 (p. 69)

| Source | Lean name | Status |
| --- | --- | --- |
| Bi-aperiodic finish-set uniqueness | `mllb_antipodal_relocation_reflections_eq` | PROVED (reversing symmetries) |

UCF ASYNC (#1051): reversing symmetries give at most one antipodal relocation
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Moving within one sector preserves the first exterior point encountered clockwise. -/
private theorem mllb_reflections_min_sector {c x y p : P} {E : Finset P}
    (hs : SameSector c E x y) (hp : p ∈ E)
    (hmin : ∀ z ∈ E, cw c x p ≤ cw c x z) :
    ∀ z ∈ E, cw c y p ≤ cw c y z := by
  have shift {a b : P} (hsector : ∀ w ∈ E, cw c a b < cw c a w) {z : P} (hz : z ∈ E) :
      cw c b z = cw c a z - cw c a b := by
    have hlt : cw c a z - cw c a b < 2 * Real.pi := by
      linarith only [(fc_cw_mem c a z).2, (fc_cw_mem c a b).1]
    rw [fc_cw_trans c a b z, fc_tm_nonneg (sub_nonneg.mpr (hsector z hz).le) hlt]
  intro z hz
  rcases hs with h | h
  · rw [shift h hp, shift h hz]
    exact sub_le_sub_right (hmin z hz) _
  · have hm := hmin z hz
    rw [shift h hp, shift h hz] at hm
    linarith only [hm]

/-- Two vectors of equal norm whose cross product vanishes are parallel: the second equals the first or its negation. Proved via the identity `dot^2 + cross^2 = |u|^2 |v|^2`. -/
private theorem mllb_reflections_parallel {u v : P}
    (hnorm : ‖u‖ = ‖v‖) (hcross : cross u v = 0) : v = u ∨ v = -u := by
  have norm_zero {w : P} (hw : ‖w‖ ^ 2 = 0) : w = 0 := by
    by_contra h
    exact pow_ne_zero 2 (fun hz => h (norm_eq_zero.mp hz)) hw
  have hself : dot v v = dot u u := by
    rw [← mlg_norm_sq, ← mlg_norm_sq, hnorm]
  have hprod : dot u v ^ 2 + cross u v ^ 2 = dot u u * dot v v := by
    simp only [dot, cross]
    ring
  rw [hcross, hself] at hprod
  have hz : (dot u v - dot u u) * (dot u v + dot u u) = 0 := by
    nlinarith only [hprod]
  rcases mul_eq_zero.mp hz with hd | hd
  · have hs : ‖v - u‖ ^ 2 = 0 := by
      rw [mlg_norm_sq]
      simp only [dot, PiLp.sub_apply] at hself hd ⊢
      nlinarith only [hself, hd]
    exact Or.inl (sub_eq_zero.mp (norm_zero hs))
  · have hs : ‖v + u‖ ^ 2 = 0 := by
      rw [mlg_norm_sq]
      simp only [dot, PiLp.add_apply] at hself hd ⊢
      nlinarith only [hself, hd]
    have hv : v + u = 0 := norm_zero hs
    right
    calc
      v = (v + u) - u := by abel
      _ = -u := by rw [hv, zero_sub]

/-- Uniqueness of the antipodal two-robot relocation set under reversing symmetries. Given a valid configuration `S` and two relocations `R₁`, `R₂` of `S`, each with two robots that are pairwise antipodal, and two orientation-reversing unit-scale frames fixing the centre and the exterior points and sending each relocation robot to its antipode, the conclusion is `R₁ = R₂`. -/
theorem mllb_antipodal_relocation_reflections_eq {S R₁ R₂ : Finset P} (hS : IsValid S)
    (h₁ : IsRelocation S R₁) (hn₁ : R₁.card = 2)
    (ha₁ : ∀ x ∈ R₁, ∀ y ∈ R₁, x ≠ y → Antipodal S x y)
    (h₂ : IsRelocation S R₂) (hn₂ : R₂.card = 2)
    (ha₂ : ∀ x ∈ R₂, ∀ y ∈ R₂, x ≠ y → Antipodal S x y)
    {F₁ F₂ : Frame}
    (hf₁ : F₁.scale = 1 ∧ F₁.toLocal (center S) = center S ∧ ¬ 0 < F₁.R.det ∧
      (extPts S).image F₁.toLocal = extPts S ∧
      ∀ x ∈ R₁, F₁.toLocal x = antipode S x)
    (hf₂ : F₂.scale = 1 ∧ F₂.toLocal (center S) = center S ∧ ¬ 0 < F₂.R.det ∧
      (extPts S).image F₂.toLocal = extPts S ∧
      ∀ x ∈ R₂, F₂.toLocal x = antipode S x) :
    R₁ = R₂ := by
  classical
  obtain ⟨f₁, hm₁, hR₁⟩ := h₁
  obtain ⟨f₂, hm₂, hR₂⟩ := h₂
  obtain ⟨hs₁, hc₁, hd₁, hE₁, hF₁⟩ := hf₁
  obtain ⟨hs₂, hc₂, hd₂, hE₂, hF₂⟩ := hf₂
  have hIcard : (intPts S).card = 2 := by
    rw [hR₁, Finset.card_image_of_injOn hm₁.1] at hn₁
    exact hn₁
  have hpartition : (extPts S).card + (intPts S).card = S.card := by
    rw [extPts, intPts, Finset.card_filter_add_card_filter_not]
  have hEne : (extPts S).Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  have hSne : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  obtain ⟨a, b, hab, hI⟩ := Finset.card_eq_two.mp hIcard
  have ha : a ∈ intPts S := by simp [hI]
  have hb : b ∈ intPts S := by simp [hI]
  let x₁ := f₁ a
  let y₁ := f₁ b
  let x₂ := f₂ a
  let y₂ := f₂ b
  have hpair₁ : R₁ = {x₁, y₁} := by
    rw [hR₁, hI, Finset.image_insert, Finset.image_singleton]
  have hpair₂ : R₂ = {x₂, y₂} := by
    rw [hR₂, hI, Finset.image_insert, Finset.image_singleton]
  have hx₁ : x₁ ∈ R₁ := by simp [hpair₁]
  have hy₁ : y₁ ∈ R₁ := by simp [hpair₁]
  have hx₂ : x₂ ∈ R₂ := by simp [hpair₂]
  have hy₂ : y₂ ∈ R₂ := by simp [hpair₂]
  have hnxy₁ : x₁ ≠ y₁ := fun h => hab (hm₁.1 ha hb h)
  have hnxy₂ : x₂ ≠ y₂ := by
    intro h
    rw [hpair₂, h] at hn₂
    simp at hn₂
  have hp₁ := ha₁ x₁ hx₁ y₁ hy₁ hnxy₁
  have hp₂ := ha₂ x₂ hx₂ y₂ hy₂ hnxy₂
  have hp₂' := ha₂ y₂ hy₂ x₂ hx₂ hnxy₂.symm
  have hr := ft_radius_pos hS
  have hx₁c := fc_sec_ne hr hp₁.1
  have hy₁c := fc_sec_ne hr hp₁.2.1
  have hx₂c := fc_sec_ne hr hp₂.1
  have hy₂c := fc_sec_ne hr hp₂.2.1
  have hEc (z : P) (hz : z ∈ extPts S) : z ≠ center S :=
    fc_sec_ne hr (fc_ext_mem hz).2
  have hanti {x y : P} (h : x - center S = -(y - center S)) : antipode S x = y := by
    unfold antipode
    rw [h]
    abel
  have hFx₁ : F₁.toLocal x₁ = y₁ := (hF₁ x₁ hx₁).trans (hanti hp₁.2.2)
  have hFx₂ : F₂.toLocal x₂ = y₂ := (hF₂ x₂ hx₂).trans (hanti hp₂.2.2)
  have hFy₂ : F₂.toLocal y₂ = x₂ := (hF₂ y₂ hy₂).trans (hanti hp₂'.2.2)
  have hbc := fc_int_ne hSne hS.2.1 hb
  have hFb {z : P} (hzc : z ≠ center S) (h : SameSector (center S) (extPts S) b z) :
      SameSector (center S) (extPts S) (F₂.toLocal b) (F₂.toLocal z) := by
    have ht := (sameSector_frame F₂ (center S) (extPts S) b z hbc hzc hEc).2 h
    rwa [hc₂, hE₂] at ht
  have hsym {u v : P} (h : SameSector (center S) (extPts S) u v) :
      SameSector (center S) (extPts S) v u := Or.elim h Or.inr Or.inl
  let g (z : P) := F₂.toLocal (F₁.toLocal z)
  have hgx₁ : g x₁ = F₂.toLocal y₁ := congrArg F₂.toLocal hFx₁
  have hsector₂ : SameSector (center S) (extPts S) (F₂.toLocal b) x₂ := by
    simpa only [hFy₂] using hFb hy₂c (hm₂.2 b hb).2
  have hsector₁ : SameSector (center S) (extPts S) (F₂.toLocal b) (g x₁) := by
    rw [hgx₁]
    exact hFb hy₁c (hm₁.2 b hb).2
  have hgE : (extPts S).image g = extPts S := by
    calc
      (extPts S).image g = ((extPts S).image F₁.toLocal).image F₂.toLocal := by
        rw [Finset.image_image]
        rfl
      _ = extPts S := by rw [hE₁, hE₂]
  have hunit (F : Frame) (hs : F.scale = 1) (hc : F.toLocal (center S) = center S)
      (z : P) : ‖F.toLocal z - center S‖ = ‖z - center S‖ := by
    calc
      ‖F.toLocal z - center S‖ = dist (F.toLocal z) (F.toLocal (center S)) := by
        rw [hc, dist_eq_norm]
      _ = ‖z - center S‖ := by rw [frame_dist, hs, one_mul, dist_eq_norm]
  have hgdist (z : P) : ‖g z - center S‖ = ‖z - center S‖ :=
    (hunit F₂ hs₂ hc₂ (F₁.toLocal z)).trans (hunit F₁ hs₁ hc₁ z)
  have hneF₁ {z : P} (hz : z ≠ center S) : F₁.toLocal z ≠ center S :=
    fun h => hz (frame_injective F₁ (h.trans hc₁.symm))
  have hgcw {u v : P} (hu : u ≠ center S) (hv : v ≠ center S) :
      cw (center S) (g u) (g v) = cw (center S) u v := by
    have houter := frame_cw F₂ (center S) (F₁.toLocal u) (F₁.toLocal v) (hneF₁ hu) (hneF₁ hv)
    have hinner := frame_cw F₁ (center S) v u hv hu
    rw [hc₂, ite_eq_right hd₂] at houter
    rw [hc₁, ite_eq_right hd₁] at hinner
    exact houter.trans hinner
  -- Follow the two relocation maps and the reflected sector of the second input.
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (extPts S) (cw (center S) x₁) hEne
  have hminA := mllb_reflections_min_sector (hsym (hm₁.2 a ha).2) hp hmin
  have hminX₂ := mllb_reflections_min_sector (hm₂.2 a ha).2 hp hminA
  have hminFb := mllb_reflections_min_sector (hsym hsector₂) hp hminX₂
  have hminG := mllb_reflections_min_sector hsector₁ hp hminFb
  have hgp : g p ∈ extPts S := hgE ▸ Finset.mem_image_of_mem g hp
  have hpre : p ∈ (extPts S).image g := hgE.symm ▸ hp
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hpre
  have hangle : cw (center S) (g x₁) (g p) = cw (center S) (g x₁) p := by
    apply le_antisymm _ (hminG _ hgp)
    rw [hgcw hx₁c (hEc p hp)]
    simpa only [← hgcw hx₁c (hEc q hq), hqp] using hmin q hq
  have hgfixp : g p = p := mlg_eq_of_cw (hgdist p) hangle
  have hgfix : g x₁ = x₁ :=
    mlg_eq_of_cw (hgdist x₁) (by simpa only [hgfixp] using hgcw (hEc p hp) hx₁c)
  have hFy₁ : F₂.toLocal y₁ = x₁ := hgx₁.symm.trans hgfix
  have hrev : cw (center S) x₁ y₂ = cw (center S) x₂ y₁ := by
    have h := frame_cw F₂ (center S) y₁ x₂ hy₁c hx₂c
    rwa [hc₂, ite_eq_right hd₂, hFy₁, hFx₂] at h
  have hnorm {z : P} (hz : OnSEC S z) : ‖z - center S‖ = radius S := by
    rw [← dist_eq_norm]
    exact hz
  have hcross₁ : cross (x₁ - center S) (y₂ - center S) =
      cross (y₁ - center S) (x₂ - center S) := by
    rw [hp₁.2.2, hp₂'.2.2]
    simp only [cross, PiLp.neg_apply]
    ring
  have hcross₂ : cross (x₂ - center S) (y₁ - center S) =
      -cross (y₁ - center S) (x₂ - center S) := by
    simp only [cross]
    ring
  have hcross : cross (y₁ - center S) (x₂ - center S) = 0 := by
    have hsin₁ := ft_sin_cw hx₁c hy₂c
    have hsin₂ := ft_sin_cw hx₂c hy₁c
    rw [hrev, hcross₁] at hsin₁
    rw [hcross₂] at hsin₂
    simp only [mlg_cplx_norm, hnorm hp₁.1, hnorm hp₁.2.1,
      hnorm hp₂.1, hnorm hp₂.2.1] at hsin₁ hsin₂
    linarith only [hsin₁, hsin₂]
  rcases mllb_reflections_parallel ((hnorm hp₁.2.1).trans (hnorm hp₂.1).symm) hcross with h | h
  · have hx₂y₁ : x₂ = y₁ := sub_left_injective h
    have hy₂x₁ : y₂ = x₁ := by rw [← hFx₂, hx₂y₁, hFy₁]
    rw [hpair₁, hpair₂, hx₂y₁, hy₂x₁]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
  · have hx₂x₁ : x₂ = x₁ := sub_left_injective (h.trans hp₁.2.2.symm)
    have hy₂y₁ : y₂ = y₁ :=
      (hanti hp₂.2.2).symm.trans ((congrArg (antipode S) hx₂x₁).trans (hanti hp₁.2.2))
    rw [hpair₁, hpair₂, hx₂x₁, hy₂y₁]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

