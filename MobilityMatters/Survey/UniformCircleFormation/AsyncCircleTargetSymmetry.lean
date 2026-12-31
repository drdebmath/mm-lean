module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSecSymmetry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupTtsSectorOfStart

@[expose] public section

/-!
# Targets commute with the symmetries of `E(S) ∪ P`

Source: [Flocchini2017Uniform] (arXiv version), §4.1, point-target correspondence and Remark 4.1.13
(pp. 25-26), as used in the proof of Proposition 4.1.22 (pp. 31-32). Subtask of #1100.

| Source | Lean name | Status |
| --- | --- | --- |
| targets commute with similarities fixing `E(S)` and `P` (Ready, n > 5) | `tts_target_symm` | PROVED |

Proof notes. The proof is in `tts_target_symm_core` below, which does not use the premise `5 < S.card` of `tts_target_symm`; both this file's
`tts_target_symm` and `fta_target_symm` in `AsyncFiveFinishTargetAnalogous.lean` are
thin applications of it.
For a frame `F` fixing `E(S)` and `P` setwise, `U = F(S)` is Valid and Ready with
`E(U) = E(S)`, `P(U) = P`, hence the same `primeSet`, centre and radius (`ft_center_radius`), and
the same relocations (`tts_reloc_iff`: an internal point `x` of `S` is sent through `P` to the
internal point `F (k x)` of `U` with `f₀ x = F (f₀ (k x))`, which has the sector start of `x`), so `pool2 U T = pool2 S T`. A
target map `(σ₁, φ₁, τ'₁)` of `U` then gives the target map `(σ, φ₁, τ'₁)` of `S`; uniqueness of
targets (`ft_target_eq`) and of the order isomorphism fixing `E` (`su_sigma_eq`, applied to `σ₁` and
`F ∘ σ ∘ F⁻¹`) finish the proof.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The shared core of `tts_target_symm` and `fta_target_symm`, without the
`5 < S.card` premise (unused in the proof): for a Valid and Ready `S` with a target
map, there is an order isomorphism `σ` of `S` onto `E(S) ∪ P` fixing `E(S)` such that
every similarity fixing `E(S)` and `P` (setwise) carries the target of `x` to the
target of `y` whenever it carries `σ x` to `σ y`. -/
theorem tts_target_symm_core {S : Finset P} (hS : IsValid S) (hR : IsReady S)
    (hτ : ∃ τ, IsTargetMap S τ) :
    ∃ σ : P → P, IsOrderIso S (primeSet S) σ ∧ (∀ x ∈ extPts S, σ x = x) ∧
      ∀ F : Frame, (extPts S).image F.toLocal = extPts S →
        (principalReloc S).image F.toLocal = principalReloc S →
        ∀ x ∈ intPts S, ∀ y ∈ intPts S, F.toLocal (σ x) = σ y →
          F.toLocal (target S x) = target S y := by
  obtain ⟨τ0, hτ0⟩ := hτ
  have h0 := hτ0
  obtain ⟨σ, φ, τ', h⟩ := h0
  simp only [] at h
  obtain ⟨hσ, hfix, -, -, -⟩ := h
  refine ⟨σ, hσ, hfix, ?_⟩
  intro F hE hP x hx y hy hxy
  have hSn := ft_valid_nonempty hS
  have hSc : ¬ IsCoRadial S := hS.2.1
  have hU : IsValid (S.image F.toLocal) := (isValid_frame F hSn).2 hS
  have hUn := ft_valid_nonempty hU
  have hRU : IsReady (S.image F.toLocal) := (isReady_frame F hSn hSc).2 hR
  have hEU : extPts (S.image F.toLocal) = extPts S := by rw [extPts_frame F hSn, hE]
  have hPU : principalReloc (S.image F.toLocal) = principalReloc S := by
    rw [std_principalReloc_frame F hS, hP]
  have hTU : primeSet (S.image F.toLocal) = primeSet S := by
    unfold primeSet
    rw [ite_eq_left hRU, ite_eq_left hR, hEU, hPU]
  have hEsub : ∀ V : Finset P, IsReady V → extPts V ⊆ primeSet V := fun V hV => by
    unfold primeSet
    rw [ite_eq_left hV]
    exact Finset.subset_union_left
  have hcS := ft_center_radius hSn (hEsub S hR) (tf_prime_sec hS)
  have hcU := ft_center_radius hUn (hEsub _ hRU) (tf_prime_sec hU)
  rw [hTU] at hcU
  have hc : center (S.image F.toLocal) = center S := hcU.1.symm.trans hcS.1
  have hr : radius (S.image F.toLocal) = radius S := hcU.2.symm.trans hcS.2
  have hcard : (S.image F.toLocal).card = S.card :=
    Finset.card_image_of_injective _ (frame_injective F)
  have hrel : IsRelocation (S.image F.toLocal) = IsRelocation S :=
    funext fun R => propext (tts_reloc_iff hS F hE hP R)
  have hpool : pool2 (S.image F.toLocal) (primeSet S) = pool2 S (primeSet S) := by
    unfold pool2
    rw [hEU, hrel]
  -- a target map of `U = F(S)`
  have hτU := tf_isTargetMap_frame F hS (std_principalReloc_frame F hS) hτ0
  have hτU' := hτU
  obtain ⟨σ₁, φ₁, τ'₁, h1⟩ := hτU'
  simp only [] at h1
  obtain ⟨hσ₁, hfix₁, hτ'₁, hcomp₁, hcase₁⟩ := h1
  rw [hTU, hc, hr, hcard] at hτ'₁
  rw [hTU, hpool, hc, hr, hcard, hEU, isReady_frame F hSn hSc] at hcase₁
  -- the corresponding target map of `S`
  have hτS : IsTargetMap S (fun z => τ'₁ (σ z)) := by
    exact ⟨σ, φ₁, τ'₁, ⟨hσ, hfix, hτ'₁, fun _ _ => rfl, hcase₁⟩⟩
  have ht := ft_target_eq hS hτS
  -- `σ₁` is `F ∘ σ ∘ F⁻¹` on `U`
  have hTF : (primeSet S).image F.toLocal = primeSet S := by
    unfold primeSet
    rw [ite_eq_left hR, Finset.image_union, hE, hP]
  have hTsec := tf_prime_sec hS
  have hTc : ¬ IsCoRadial (primeSet S) := fc_noCoRad_onSEC hTsec
  have hxS := (fc_int_mem hx).1
  have hyS := (fc_int_mem hy).1
  have hTn : (primeSet S).Nonempty := ⟨σ x, hσ.1.mapsTo hxS⟩
  have hσ' := tf_iso F hSn hSc hTn hTc hσ
  rw [hTF, ← hTU] at hσ'
  have hfix' : ∀ z ∈ extPts (S.image F.toLocal),
      (fun w => F.toLocal (σ ((invFrame F).toLocal w))) z = z := by
    intro z hz
    rw [extPts_frame F hSn] at hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
    simp only [invFrame_toLocal]
    rw [hfix e he]
  have hσeq := su_sigma_eq hU.1 hU.2.1 hσ₁ hσ' hfix₁ hfix'
  have hFx : F.toLocal x ∈ S.image F.toLocal := Finset.mem_image_of_mem _ hxS
  have e1 : target (S.image F.toLocal) (F.toLocal x) = τ'₁ (σ₁ (F.toLocal x)) :=
    (ft_target_eq hU hτU _ hFx).trans (hcomp₁ _ hFx)
  have e2 : σ₁ (F.toLocal x) = σ y := by
    have := hσeq _ hFx
    simp only [invFrame_toLocal] at this
    rw [this, hxy]
  calc F.toLocal (target S x) = target (S.image F.toLocal) (F.toLocal x) :=
        (std_target_frame F hS hxS).symm
    _ = τ'₁ (σ y) := by rw [e1, e2]
    _ = target S y := (ht y hyS).symm

/-- For a Valid and Ready `S` with a target map, there is an order isomorphism `σ` of `S` onto
`E(S) ∪ P` fixing `E(S)` such that every similarity fixing `E(S)` and `P` (setwise) carries the
target of `x` to the target of `y` whenever it carries `σ x` to `σ y`. -/
theorem tts_target_symm {S : Finset P} (hn : 5 < S.card) (hS : IsValid S) (hR : IsReady S)
    (hτ : ∃ τ, IsTargetMap S τ) :
    ∃ σ : P → P, IsOrderIso S (primeSet S) σ ∧ (∀ x ∈ extPts S, σ x = x) ∧
      ∀ F : Frame, (extPts S).image F.toLocal = extPts S →
        (principalReloc S).image F.toLocal = principalReloc S →
        ∀ x ∈ intPts S, ∀ y ∈ intPts S, F.toLocal (σ x) = σ y →
          F.toLocal (target S x) = target S y := tts_target_symm_core hS hR hτ


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
