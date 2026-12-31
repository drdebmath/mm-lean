module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkUnlockedTargetConc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkUnlockedLanding

@[expose] public section

/-!
# Unlocked many-link step: walkers land in the heaviest external concordance class

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.11 pp. 66–68, with concordance p. 22,
targets and pools pp. 25–26 and Props. 4.1.16–4.1.22 pp. 26–32.

Let `M = manyLinkMiddle A` and `R = (intPts M).image (target M)`. Subtask #1070
(`mlug_landing_target`) shows that the landing of the walkers is `R`; subtask #1069
(`mlug_target_conc`) gives `K ⊆ extPts M = A \ W` with `maxConc A ≤ |K|` and `K ∪ R` inside one
concordance class of `extPts M ∪ R = B`. Since the landing is disjoint from `A \ W`
(`hg.landing_disjoint`) and has `|W|` points (`hg.landing_image`, `hg.order` injective), that class
has at least `maxConc A + |W| ≥ |C \ W| + |W|` points for every concordance class `C` of `A`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 67–68, pools pp. 25–26, Props. 4.1.20–4.1.22 pp. 30–32 | `many_link_unlocked_grow` | PROVED (from subtasks #1070 `mlug_landing_target` and #1069 `mlug_target_conc`, both sorry-free) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_unlocked_grow {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hu : ¬ IsLocked A) :
    ∃ y ∈ B, ∀ x ∈ A,
      (concordanceClass A x \ stdWalker A).card + (stdWalker A).card ≤
        (concordanceClass B y).card := by
  obtain ⟨hT, hR, hL⟩ := mlug_landing_target hn h hm hg hp ha hb hsep hu
  obtain ⟨K, hKE, hKc, y, hy, hsub⟩ := mlug_target_conc hn h hm hg hp ha hb hT hR
  rw [← hL] at hy hsub
  have hB : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := h.2.2.2.2
  have hext := hm.external
  refine ⟨y, by rw [hB]; exact Finset.mem_union_right _ hy, fun x hx => ?_⟩
  rw [← hB] at hsub
  have hdisj : Disjoint K (manyLinkLanding A) := by
    rw [hext] at hKE
    exact (Finset.disjoint_of_subset_right hKE hg.landing_disjoint).symm
  have hcardL : (manyLinkLanding A).card = (stdWalker A).card := by
    rw [← hg.landing_image]
    refine Finset.card_image_of_injOn ?_
    intro a ha' b hb' hab
    have hsubA : stdWalker A ⊆ A := Finset.filter_subset _ _
    exact hg.order.1.injOn (hsubA ha') (hsubA hb') hab
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcardL] at h1
  have h2 : (concordanceClass A x \ stdWalker A).card ≤ (concordanceClass A x).card :=
    Finset.card_le_card Finset.sdiff_subset
  have h3 : (concordanceClass A x).card ≤ maxConc A :=
    Finset.le_sup (f := fun x => (concordanceClass A x).card) hx
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
