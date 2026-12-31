module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFgRadialAlphaseq

@[expose] public section

/-!
# Shared proof of `ready_finished_waiting`

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Props. 4.1.20, 4.1.22 | `rfw_ready_finished_waiting` | PROVED |
| Flocchini2017Uniform, §4.1 angle sequences | `rfw_mu_eq` | PROVED |

Proof notes. These are the proofs that `ready_finished_waiting` / `ce_mu_eq`
(`AsyncCircleCautiousEntry`) and `fg_ready_finished_waiting` / `fg_ce_mu_eq`
(`AsyncCirclePhaseFinishGeom`) used to repeat; each of those names is now a thin application
of the theorem here. A Ready set whose internal points lie on their finish lines is the radial
image of `E(S) ∪ F`, whose finish points have equal angle sequences.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Radial images with the same centre have the same angle sequences `μ` (shared proof of `ce_mu_eq`). -/
theorem rfw_mu_eq {S B : Finset P} {h : P → P} (hbij : Set.BijOn h (S : Set P) (B : Set P))
    (hc : center B = center S) (hCS : ¬ IsCoRadial S) (hCB : ¬ IsCoRadial B) (h2 : 2 ≤ S.card)
    (hray : ∀ x ∈ S, ∃ t : ℝ, 0 < t ∧ h x - center S = t • (x - center S)) :
    ∀ x ∈ S, mu B (h x) = mu S x := by
  have himg : S.image h = B := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact hbij.image_eq
  intro x hx
  have ha := dup_fg_radial_alphaSeq hc hCS hCB h2 himg hbij.injOn hray x hx
  unfold mu betaSeq
  rw [ha]

/-- A Valid Ready set with no point strictly inside SED/3 and every internal point on its finish
line is Waiting (shared proof of `ready_finished_waiting`). -/
theorem rfw_ready_finished_waiting {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {S : Finset P} (hcard : S.card = n) (hV : IsValid S) (hRd : IsReady S)
    (hno : ∀ x ∈ S, ¬ InInt3 S x) (hfin : ∀ x ∈ intPts S, OnFinishLine Fs S x) :
    IsWaiting S := by
  refine ⟨hno, ?_⟩
  have hr : 0 < radius S := ft_radius_pos hV
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hV.1; omega)
  obtain ⟨⟨hiso, -⟩, hon⟩ := hR.finish_corr S hcard hV hRd
  have hBon : ∀ t ∈ extPts S ∪ (intPts S).image (Fs S), OnSEC S t := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact (fc_ext_mem h).2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact hon x hx
  have hcr := ft_center_radius hSn Finset.subset_union_left hBon
  have hmu := rfw_mu_eq hiso.1 hcr.1 hV.2.1 (fc_noCoRad_onSEC hBon) (by have := hV.1; omega) (by
    intro x hx
    by_cases hxE : x ∈ extPts S
    · simp only [hxE, ↓reduceIte]
      exact ⟨1, one_pos, (one_smul _ _).symm⟩
    · simp only [hxE, ↓reduceIte]
      have hxI : x ∈ intPts S := by
        simp only [intPts, Finset.mem_filter]
        exact ⟨hx, fun h => hxE (by simp only [extPts, Finset.mem_filter]; exact ⟨hx, h⟩)⟩
      obtain ⟨r1, r2, h1, h2, h12⟩ := (hfin x hxI).exists_pos
        (sub_ne_zero.2 (fc_int_ne hSn hV.2.1 hxI)) (sub_ne_zero.2 (fc_sec_ne hr (hon x hxI)))
      refine ⟨r1 / r2, div_pos h1 h2, ?_⟩
      rw [div_eq_inv_mul, mul_smul, h12, smul_smul, inv_mul_cancel₀ h2.ne', one_smul])
  intro x hx y hy
  have hxE : x ∉ extPts S := fun h => (fc_int_mem hx).2 (fc_ext_mem h).2
  have hyE : y ∉ extPts S := fun h => (fc_int_mem hy).2 (fc_ext_mem h).2
  have h1 := hmu x (fc_int_mem hx).1
  have h2 := hmu y (fc_int_mem hy).1
  simp only [hxE, hyE, ↓reduceIte] at h1 h2
  rw [← h1, ← h2]
  exact hR.finish_analogous S hcard hV hRd _ (Finset.mem_image_of_mem _ hx) _
    (Finset.mem_image_of_mem _ hy)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
