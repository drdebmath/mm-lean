module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairSymmetry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairReflections
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairHalfTurn

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case: at most one antipodal finish pair

Source: [Flocchini2017Uniform] (arXiv version), finish-set definition p. 30 (Bi-aperiodic
branch, the `∃!` guard; the paper's Prop. 4.1.20 shows existence only) and Lemma 5.3.12
pp. 68-69. Subtask of #1046.
`M = manyLinkMiddle A`, `P = principalReloc M`, `T = E(M) ∪ P`.

| Source | Lean name | Status |
| --- | --- | --- |
| finish set p. 30 (uniqueness), Lemma 5.3.12 p. 69 | `mllb_pair_eq` | PROVED (from #1054-#1056) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem mllb_pair_eq {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hB : B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A))
    (hbi : alphaMin A = betaMin A)
    (hLU : IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) ∧
      IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
        (principalReloc (manyLinkMiddle A)))
    (hnu : ¬ IsUniAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)))
    {R₁ R₂ : Finset P}
    (h₁ : IsRelocation (manyLinkMiddle A) R₁ ∧ R₁.card = 2 ∧
      (∀ x ∈ R₁, ∀ y ∈ R₁, x ≠ y → Antipodal (manyLinkMiddle A) x y) ∧
      IsAnalogyClass (extPts (manyLinkMiddle A) ∪ R₁) R₁)
    (h₂ : IsRelocation (manyLinkMiddle A) R₂ ∧ R₂.card = 2 ∧
      (∀ x ∈ R₂, ∀ y ∈ R₂, x ≠ y → Antipodal (manyLinkMiddle A) x y) ∧
      IsAnalogyClass (extPts (manyLinkMiddle A) ∪ R₂) R₂) :
    R₁ = R₂ := by
  obtain ⟨hvalid, hsec⟩ := std_relocation_valid hm.valid hp.1
  have haper := locked_sec_aperiodic hvalid hsec hLU.1
  obtain ⟨hr₁, hn₁, ha₁, hc₁⟩ := h₁
  obtain ⟨hr₂, hn₂, ha₂, hc₂⟩ := h₂
  rcases mllb_antipodal_relocation_symmetry hm.valid hr₁ hn₁ ha₁ hc₁ with hE | ⟨F₁, hf₁⟩
  · exact (mllb_antipodal_halfturn_not_aperiodic hm.valid hp hr₁ hn₁ ha₁ hE haper).elim
  rcases mllb_antipodal_relocation_symmetry hm.valid hr₂ hn₂ ha₂ hc₂ with hE | ⟨F₂, hf₂⟩
  · exact (mllb_antipodal_halfturn_not_aperiodic hm.valid hp hr₂ hn₂ ha₂ hE haper).elim
  exact mllb_antipodal_relocation_reflections_eq hm.valid hr₁ hn₁ ha₁ hr₂ hn₂ ha₂ hf₁ hf₂

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
