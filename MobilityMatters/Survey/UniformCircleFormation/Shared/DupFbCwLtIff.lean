module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03

@[expose] public section

/-!
# Shared helpers: clockwise order read at another anchor, and a sector cannot cross a half-plane line

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 (proof) | `dup_fb_cw_lt_iff` | PROVED |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 (proof) | `dup_fb_side` | PROVED |

One proof of each, shared by `AsyncCircleFinishTransport` (`fb_cw_lt_iff`, `fb_side`) and
`AsyncCirclePhaseFinishGeom` (`fg_fb_cw_lt_iff`, `fg_fb_side`), which apply it.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The clockwise order seen from `y`, read on the angles anchored at `e`. -/
theorem dup_fb_cw_lt_iff {c e y z w : P} :
    cw c y z < cw c y w ↔
      (¬ cw c e z < cw c e y ∧ ¬ cw c e w < cw c e y ∧ cw c e z < cw c e w) ∨
      (cw c e z < cw c e y ∧ cw c e w < cw c e y ∧ cw c e z < cw c e w) ∨
      (¬ cw c e z < cw c e y ∧ cw c e w < cw c e y) := by
  obtain ⟨hz0, hz1⟩ := ucf_cw_mem c e z
  obtain ⟨hw0, hw1⟩ := ucf_cw_mem c e w
  rcases le_or_gt (cw c e y) (cw c e z) with hz | hz <;>
    rcases le_or_gt (cw c e y) (cw c e w) with hw | hw
  · rw [ucf_cw_ge hz, ucf_cw_ge hw]
    constructor
    · intro h
      exact Or.inl ⟨not_lt.2 hz, not_lt.2 hw, by linarith⟩
    · rintro (⟨-, -, h⟩ | ⟨h, -, -⟩ | ⟨-, h⟩) <;> linarith
  · rw [ucf_cw_ge hz, ucf_cw_lt hw]
    constructor
    · intro _
      exact Or.inr (Or.inr ⟨not_lt.2 hz, hw⟩)
    · intro _
      linarith
  · rw [ucf_cw_lt hz, ucf_cw_ge hw]
    constructor
    · intro h
      linarith
    · rintro (⟨h, -, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩)
      · exact absurd hz h
      · linarith
      · exact absurd hz h
  · rw [ucf_cw_lt hz, ucf_cw_lt hw]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨hz, hw, by linarith⟩)
    · rintro (⟨h, -, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩)
      · exact absurd hz h
      · linarith
      · exact absurd hz h

/-- A main sector cannot cross the boundary line of a closed half-plane through the centre that
contains `E(S)` (the argument of `std_relocation_valid`). -/
theorem dup_fb_side {S : Finset P} (hSn : S.Nonempty) (hr : 0 < radius S) {w : P} (hw0 : w ≠ 0)
    (hE : ∀ e ∈ extPts S, cross w (e - center S) ≤ 0) {x y : P} (hxc : x ≠ center S)
    (hyc : y ≠ center S) (hx : 0 < cross w (x - center S)) (hy : cross w (y - center S) ≤ 0)
    (hsec : SameSector (center S) (extPts S) x y) : False := by
  set c := center S
  obtain ⟨e1, he1, hc1, hd1⟩ := ft_antipodal hSn hr hw0 hE (s := 1) one_ne_zero
  obtain ⟨e2, he2, hc2, hd2⟩ := ft_antipodal hSn hr hw0 hE (s := -1) (by norm_num)
  have he1c : e1 ≠ c := fc_sec_ne hr (fc_ext_mem he1).2
  have he2c : e2 ≠ c := fc_sec_ne hr (fc_ext_mem he2).2
  have hww : 0 < dot w w := by
    rcases lt_or_eq_of_le (ft_dot_self_nonneg w) with h | h
    · exact h
    · exact absurd (ft_zero_of hw0 (by simp [cross]; ring) h.symm) hw0
  have l1 := ft_lagrange w (e1 - c) (x - c)
  have l1' := ft_lagrange w (e1 - c) (y - c)
  have l2 := ft_lagrange w (e2 - c) (x - c)
  have l2' := ft_lagrange w (e2 - c) (y - c)
  rw [hc1, zero_mul, sub_zero] at l1 l1'
  rw [hc2, zero_mul, sub_zero] at l2 l2'
  simp only [one_mul] at hd1
  have hd2' : dot w (e2 - c) < 0 := by linarith
  have s1 := ft_sin_cw he1c hxc
  have s1' := ft_sin_cw he1c hyc
  have s2 := ft_sin_cw he2c hxc
  have s2' := ft_sin_cw he2c hyc
  have n1 := norm_pos_iff.2 (ft_cplx_ne he1c)
  have n2 := norm_pos_iff.2 (ft_cplx_ne he2c)
  have nx := norm_pos_iff.2 (ft_cplx_ne hxc)
  have nf := norm_pos_iff.2 (ft_cplx_ne hyc)
  have cA : 0 < cross (e1 - c) (x - c) := by
    have : 0 < dot w (e1 - c) * cross w (x - c) := mul_pos hd1 hx
    rw [l1] at this; exact pos_of_mul_pos_right this hww.le
  have cB : cross (e1 - c) (y - c) ≤ 0 := by
    have : dot w (e1 - c) * cross w (y - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd1.le hy
    rw [l1'] at this
    by_contra hh; push Not at hh; have := mul_pos hww hh; linarith
  have cA2 : cross (e2 - c) (x - c) < 0 := by
    have : dot w (e2 - c) * cross w (x - c) < 0 := mul_neg_of_neg_of_pos hd2' hx
    rw [l2] at this
    by_contra hh; push Not at hh; have := mul_nonneg hww.le hh; linarith
  have cB2 : 0 ≤ cross (e2 - c) (y - c) := by
    have : 0 ≤ dot w (e2 - c) * cross w (y - c) := mul_nonneg_of_nonpos_of_nonpos hd2'.le hy
    rw [l2'] at this
    by_contra hh; push Not at hh; have := mul_neg_of_pos_of_neg hww hh; linarith
  have sA : Real.sin (cw c e1 x) < 0 := by
    by_contra hh; push Not at hh; have := mul_nonneg hh (mul_pos n1 nx).le; linarith
  have sB : 0 ≤ Real.sin (cw c e1 y) := by
    by_contra hh; push Not at hh; have := mul_neg_of_neg_of_pos hh (mul_pos n1 nf); linarith
  have sA2 : 0 < Real.sin (cw c e2 x) := by
    by_contra hh; push Not at hh
    have := mul_nonpos_of_nonpos_of_nonneg hh (mul_pos n2 nx).le; linarith
  have sB2 : Real.sin (cw c e2 y) ≤ 0 := by
    by_contra hh; push Not at hh; have := mul_pos hh (mul_pos n2 nf); linarith
  obtain ⟨A0, A1⟩ := ucf_cw_mem c e1 x
  obtain ⟨B0, B1⟩ := ucf_cw_mem c e1 y
  obtain ⟨A20, A21⟩ := ucf_cw_mem c e2 x
  obtain ⟨B20, B21⟩ := ucf_cw_mem c e2 y
  have hA : Real.pi < cw c e1 x := ft_pi_lt_of_sin_neg A0 sA
  have hB : cw c e1 y ≤ Real.pi := by
    by_contra hh; push Not at hh; have := ft_sin_neg_of hh B1; linarith
  have hA2 : 0 < cw c e2 x ∧ cw c e2 x < Real.pi := by
    refine ⟨lt_of_le_of_ne A20 fun h => by rw [← h, Real.sin_zero] at sA2; exact lt_irrefl _ sA2,
      lt_of_le_of_ne ?_ fun h => by rw [h, Real.sin_pi] at sA2; exact lt_irrefl _ sA2⟩
    by_contra hh; push Not at hh
    have := ft_sin_neg_of hh A21; linarith
  have hB2 : cw c e2 y = 0 ∨ Real.pi ≤ cw c e2 y := by
    by_contra hh; push Not at hh
    have := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne B20 (Ne.symm hh.1)) hh.2
    linarith
  rcases hsec with h | h
  · have h1 := h e1 he1
    rw [ucf_cw_trans c e1 x y, ucf_cw_trans c e1 x e1, fc_cw_self,
      ucf_tm_neg (by linarith) (by linarith), ucf_tm_neg (by linarith) (by linarith)] at h1
    linarith
  · have h2 := h e2 he2
    rw [ucf_cw_trans c e2 y x, ucf_cw_trans c e2 y e2, fc_cw_self] at h2
    rcases hB2 with hb | hb
    · rw [hb, sub_zero, sub_self, ucf_tm_zero, ucf_tm_nonneg A20 A21] at h2
      linarith
    · rw [ucf_tm_neg (by linarith) (by linarith), ucf_tm_neg (by linarith) (by linarith)] at h2
      linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
