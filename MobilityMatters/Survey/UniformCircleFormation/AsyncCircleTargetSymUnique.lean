module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymNoAxisPt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupAuPolySubset

@[expose] public section

/-!
# Uniqueness of symmetric point-target correspondences

Source: Flocchini2017Uniform.arxiv.pdf, §4.1, pp. 25–26 (third and fourth cases of the
point-target correspondence) and Remark 4.1.13 (uniqueness).

| Source | Lean name | Status |
| --- | --- | --- |
| Remark 4.1.13 p. 26, symmetric cases | `target_eq_of_isTargetMap_axis` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- For a valid configuration `S` (`hS : IsValid S`) whose `primeSet S` has an axis of symmetry (`ha : HasAxis (primeSet S)`) with some point of `primeSet S` on an axis (`hx : ∃ x ∈ primeSet S, OnSomeAxis (primeSet S) x`), any two point-target correspondences `τ₁` and `τ₂` (`h₁ : IsTargetMap S τ₁`, `h₂ : IsTargetMap S τ₂`) agree on every `y ∈ S` (`τ₁ y = τ₂ y`). -/
private theorem symUnique_agree_onAxis {S : Finset P} (hS : IsValid S) (ha : HasAxis (primeSet S))
    (hx : ∃ x ∈ primeSet S, OnSomeAxis (primeSet S) x) {τ₁ τ₂ : P → P}
    (h₁ : IsTargetMap S τ₁) (h₂ : IsTargetMap S τ₂) : ∀ y ∈ S, τ₁ y = τ₂ y := by
  obtain ⟨σ₁, φ₁, t₁, h₁⟩ := h₁
  obtain ⟨σ₂, φ₂, t₂, h₂⟩ := h₂
  dsimp only at h₁ h₂
  obtain ⟨hσ₁, hE₁, ht₁, hτ₁, hc₁⟩ := h₁
  obtain ⟨hσ₂, hE₂, ht₂, hτ₂, hc₂⟩ := h₂
  have k₁ : ∀ x ∈ primeSet S, OnSomeAxis (primeSet S) x → t₁ x = x := by
    rcases hc₁ with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨-, -, h⟩ | ⟨-, hn, -⟩
    · exact absurd ha hn
    · exact absurd ha hn
    · exact h
    · exact absurd hx hn
  have k₂ : ∀ x ∈ primeSet S, OnSomeAxis (primeSet S) x → t₂ x = x := by
    rcases hc₂ with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨-, -, h⟩ | ⟨-, hn, -⟩
    · exact absurd ha hn
    · exact absurd ha hn
    · exact h
    · exact absurd hx hn
  obtain ⟨x, hxT, hxa⟩ := hx
  have hx₁ := k₁ x hxT hxa
  have hx₂ := k₂ x hxT hxa
  have hσ := su_sigma_eq hS.1 hS.2.1 hσ₁ hσ₂ hE₁ hE₂
  have hm₁ := ht₁.1.1 hxT
  have hm₂ := ht₂.1.1 hxT
  rw [hx₁, Finset.mem_coe] at hm₁
  rw [hx₂, Finset.mem_coe] at hm₂
  have hn : 0 < S.card := by
    have := hS.1
    omega
  have hTg := ucf_poly_eq hn hm₁ hm₂
  obtain ⟨s₀, hs₀, hs₀x⟩ := hσ₁.1.2.2 hxT
  have hcovT := su_cover_map hσ₁ hs₀ (su_cover hS.2.1 hs₀)
  rw [hs₀x] at hcovT
  have ht := su_agree ht₁.2 ht₂.2 hTg hxT hcovT (hx₁.trans hx₂.symm)
  intro y hy
  rw [hτ₁ y hy, hτ₂ y hy, hσ y hy]
  exact ht _ (hσ₂.1.1 hy)

/-- For a valid configuration `S` (`hS : IsValid S`) whose `primeSet S` has an axis of symmetry (`ha : HasAxis (primeSet S)`), if `τ : P → P` is a point-target correspondence (`hτ : IsTargetMap S τ`), then `target S x = τ x` for every `x ∈ S`. This handles both cases via `symUnique_agree_onAxis` and `targetMap_agree_noAxisPt`, depending on whether some point of `primeSet S` satisfies `OnSomeAxis (primeSet S)`. -/
theorem target_eq_of_isTargetMap_axis {S : Finset P} (hS : IsValid S)
    (ha : HasAxis (primeSet S)) {τ : P → P} (hτ : IsTargetMap S τ) :
    ∀ x ∈ S, target S x = τ x := by
  have hex : ∃ τ, IsTargetMap S τ := ⟨τ, hτ⟩
  have h0 : IsTargetMap S (Classical.choose hex) := Classical.choose_spec hex
  have hagree : ∀ x ∈ S, Classical.choose hex x = τ x := by
    by_cases hx : ∃ x ∈ primeSet S, OnSomeAxis (primeSet S) x
    · exact symUnique_agree_onAxis hS ha hx h0 hτ
    · exact targetMap_agree_noAxisPt hS ha hx h0 hτ
  intro x hx
  unfold target
  rw [dif_pos hex]
  exact hagree x hx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
