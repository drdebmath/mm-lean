module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAsymUnlocked
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAsymLocked

@[expose] public section

/-!
# Prove asymmetric satisfaction progress by concordance

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 67–68 | `many_link_asymmetric_satisfaction` | PROVED (from `satisfied_card_eq_maxConc` #989, `many_link_locked_maxConc` #991, `many_link_unlocked_maxConc` #990, all sorry-free; `ManyLinkRadialFacts`/`ManyLinkRelocationFacts` are hypotheses of the fixed statement; under the amended finishSet guard `FinishOverride`, a documented deviation, #732 ruling 23 Nov 2026) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_asymmetric_satisfaction {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e) :
    (A.filter (Satisfied A)).card ≤ (B.filter (Satisfied B)).card ∧
      (¬ IsLocked A → (A.filter (Satisfied A)).card < (B.filter (Satisfied B)).card) := by
  have hA : (A.filter (Satisfied A)).card = maxConc A := by
    obtain ⟨-, hvA, hsA, -, -⟩ := h
    exact satisfied_card_eq_maxConc hvA hsA ha
  have hB : (B.filter (Satisfied B)).card = maxConc B :=
    satisfied_card_eq_maxConc hg.valid hg.onSEC hb
  rw [hA, hB]
  by_cases hl : IsLocked A
  · exact ⟨many_link_locked_maxConc hn h hm hg hp ha hb hsep hl, fun hu => (hu hl).elim⟩
  · have hlt := many_link_unlocked_maxConc hn h hm hg hp ha hb hsep hl
    exact ⟨hlt.le, fun _ => hlt⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
