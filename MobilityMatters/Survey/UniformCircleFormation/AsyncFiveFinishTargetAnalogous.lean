module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTentativeAnalogous
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupTtsSectorOfStart

@[expose] public section

/-!
# Five robots: the target relocation is analogous, given principal analogy

Source: [Flocchini2017Uniform] (arXiv version), Proposition 4.1.22 and its proof, pp. 31-32
(branch `R = T` of the tentative finish set), as used for five robots in Theorem 5.4.3, p. 74.
Subtask of #1258 (hub task #1314).

| Source | Lean name | Status |
| --- | --- | --- |
| targets commute with similarities fixing `E(S)` and `P` (Ready, any size) | `fta_target_symm` | PROVED |
| Prop. 4.1.22 pp. 31-32, target relocation, from principal analogy `hPA` | `five_target_analogous` | PROVED (CONDITIONAL: `hPA`, the analogy of the principal relocation, Prop. 4.1.22 first part, taken as an explicit input) |

Proof notes. `fta_target_symm` is a thin application of `tts_target_symm_core` in
`AsyncCircleTargetSymmetry.lean` (reached through `AsyncCircleTentativeAnalogous.lean`),
proved without the size premise `5 < S.card`, which the proof does not use. The proof of
`tta_target_analogous` (AsyncCircleTentativeAnalogous.lean) likewise does not use its premise
`5 < S.card` except through target symmetry and principal analogy; the relocation helpers
`tts_sector_of_start`, `tts_reloc_mp` and `tts_reloc_iff` are shared from
`Shared/DupTtsSectorOfStart.lean`; the second receives principal analogy as `hPA`. No paper
result is assumed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For a Valid and Ready `S` with a target map, there is an order isomorphism `σ` of `S` onto
`E(S) ∪ P` fixing `E(S)` such that every similarity fixing `E(S)` and `P` (setwise) carries the
target of `x` to the target of `y` whenever it carries `σ x` to `σ y`. -/
theorem fta_target_symm {S : Finset P} (hS : IsValid S) (hR : IsReady S)
    (hτ : ∃ τ, IsTargetMap S τ) :
    ∃ σ : P → P, IsOrderIso S (primeSet S) σ ∧ (∀ x ∈ extPts S, σ x = x) ∧
      ∀ F : Frame, (extPts S).image F.toLocal = extPts S →
        (principalReloc S).image F.toLocal = principalReloc S →
        ∀ x ∈ intPts S, ∀ y ∈ intPts S, F.toLocal (σ x) = σ y →
          F.toLocal (target S x) = target S y :=
  tts_target_symm_core hS hR hτ

/-- Target relocation is analogous, given principal analogy (Prop. 4.1.22, branch `R = T`). For a Valid and Ready `S`, assume that all points of the principal relocation `P` have the same analogy class `mu` in `E(S) ∪ P` (`hPA`), that `P` is a maximal analogy class there (`hP`), and that the image of the internal points under `target S` is a relocation of `S` (`hT`). Then all points of that target relocation have the same `mu` in `E(S) ∪ (target relocation)`. If `S` has no target map, `target S` is the identity, which contradicts `hT`, so that case is vacuous. -/
theorem five_target_analogous {S : Finset P} (hS : IsValid S) (hR : IsReady S)
    (hPA : ∀ x ∈ principalReloc S, ∀ y ∈ principalReloc S,
      mu (extPts S ∪ principalReloc S) x = mu (extPts S ∪ principalReloc S) y)
    (hP : ¬ ∃ C, IsAnalogyClass (extPts S ∪ principalReloc S) C ∧ principalReloc S ⊂ C)
    (hT : IsRelocation S ((intPts S).image (target S))) :
    ∀ x ∈ (intPts S).image (target S), ∀ y ∈ (intPts S).image (target S),
      mu (extPts S ∪ (intPts S).image (target S)) x =
        mu (extPts S ∪ (intPts S).image (target S)) y := by
  by_cases hτ : ∃ τ, IsTargetMap S τ
  swap
  · intro x hx
    exfalso
    have hon := fr_reloc_onSEC hT hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    have hta : target S a = a := by
      simp only [target, hτ, ↓reduceDIte]
    rw [hta] at hon
    exact (Finset.mem_filter.1 ha).2 hon
  obtain ⟨σ, hσ, hσE, hsym⟩ := fta_target_symm hS hR hτ
  have hprime : primeSet S = extPts S ∪ principalReloc S := by
    simp only [primeSet, hR, ite_true]
  rw [hprime] at hσ
  have hPspec := std_principalReloc_spec hS
  have hPE : ∀ p ∈ principalReloc S, p ∉ extPts S := by
    intro p hp
    obtain ⟨f, hf, hfeq⟩ := hPspec.1
    rw [hfeq] at hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    exact fr_sameSector_ne (hf.2 z hz).2
  have hextS : extPts S ⊆ S := Finset.filter_subset _ _
  have hσI : ∀ a ∈ intPts S, σ a ∈ principalReloc S := by
    intro a ha
    have haS : a ∈ S := (Finset.mem_filter.1 ha).1
    have hmem : σ a ∈ extPts S ∪ principalReloc S :=
      hσ.1.mapsTo (Finset.mem_coe.2 haS)
    rcases Finset.mem_union.1 hmem with h | h
    · exfalso
      have h1 : σ (σ a) = σ a := hσE _ h
      have h2 : σ a = a :=
        hσ.1.injOn (Finset.mem_coe.2 (hextS h)) (Finset.mem_coe.2 haS) h1
      have hon : OnSEC S (σ a) := (Finset.mem_filter.1 h).2
      rw [h2] at hon
      exact (Finset.mem_filter.1 ha).2 hon
    · exact h
  have hσsurj : ∀ p ∈ principalReloc S, ∃ b ∈ intPts S, σ b = p := by
    intro p hp
    obtain ⟨b, hb, hbp⟩ :=
      hσ.1.surjOn (Finset.mem_coe.2 (Finset.mem_union_right (extPts S) hp))
    have hb' : b ∈ S := Finset.mem_coe.1 hb
    refine ⟨b, Finset.mem_filter.2 ⟨hb', fun hon => ?_⟩, hbp⟩
    have hbE : b ∈ extPts S := Finset.mem_filter.2 ⟨hb', hon⟩
    exact hPE p hp (by rw [← hbp, hσE b hbE]; exact hbE)
  have hpa := hPA
  obtain ⟨hUV, hUsec⟩ := std_relocation_valid hS hPspec.1
  have hcls : ∀ p ∈ principalReloc S,
      analogyClass (extPts S ∪ principalReloc S) p = principalReloc S := by
    intro p hp
    have hsub : principalReloc S ⊆ analogyClass (extPts S ∪ principalReloc S) p := by
      intro q hq
      exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ hq, hpa q hq p hp⟩
    by_contra hne
    exact hP ⟨_, ⟨p, Finset.mem_union_right _ hp, rfl⟩,
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hne h.symm⟩⟩
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  have hUne : (extPts S ∪ principalReloc S).Nonempty :=
    ⟨σ a, Finset.mem_union_right _ (hσI a ha)⟩
  obtain ⟨F, hFU, hFab⟩ := tss_symm_of_mu hUV hUsec (Finset.mem_union_right _ (hσI a ha))
    (Finset.mem_union_right _ (hσI b hb)) (hpa _ (hσI a ha) _ (hσI b hb))
  have hFP : (principalReloc S).image F.toLocal = principalReloc S := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      have hmu := mu_frame F hUne hUV.2.1 (Finset.mem_union_right (extPts S) hq0)
      rw [hFU] at hmu
      have hmem : F.toLocal q0 ∈ extPts S ∪ principalReloc S := by
        rw [← hFU]
        exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ hq0)
      rw [← hcls q0 hq0]
      exact Finset.mem_filter.2 ⟨hmem, hmu⟩
    · exact (Finset.card_image_of_injective _ (frame_injective F)).ge
  have hFE : (extPts S).image F.toLocal = extPts S := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      have hmem : F.toLocal q0 ∈ extPts S ∪ principalReloc S := by
        rw [← hFU]
        exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hq0)
      rcases Finset.mem_union.1 hmem with h | h
      · exact h
      · exfalso
        rw [← hFP] at h
        obtain ⟨q1, hq1, hq1e⟩ := Finset.mem_image.1 h
        have h10 : q1 = q0 := frame_injective F hq1e
        exact hPE q1 hq1 (by rw [h10]; exact hq0)
    · exact (Finset.card_image_of_injective _ (frame_injective F)).ge
  have hFT : ((intPts S).image (target S)).image F.toLocal = (intPts S).image (target S) := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hq0
      have hm : F.toLocal (σ a') ∈ principalReloc S := by
        rw [← hFP]
        exact Finset.mem_image_of_mem _ (hσI a' ha')
      obtain ⟨b', hb', hbe⟩ := hσsurj _ hm
      rw [hsym F hFE hFP a' ha' b' hb' hbe.symm]
      exact Finset.mem_image_of_mem _ hb'
    · exact (Finset.card_image_of_injective _ (frame_injective F)).ge
  have hFU' : (extPts S ∪ (intPts S).image (target S)).image F.toLocal =
      extPts S ∪ (intPts S).image (target S) := by
    rw [Finset.image_union, hFE, hFT]
  have hU'V := (std_relocation_valid hS hT).1
  have hxa : target S a ∈ extPts S ∪ (intPts S).image (target S) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have hmu := mu_frame F ⟨_, hxa⟩ hU'V.2.1 hxa
  rw [hFU', hsym F hFE hFP a ha b hb hFab] at hmu
  exact hmu.symm


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
