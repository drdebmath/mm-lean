module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSatisfiedConcordant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkUnlockedGrow

@[expose] public section

/-!
# Unlocked asymmetric step: the heaviest concordance class grows

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.11 pp. 66–68, with the target
definition and pools pp. 25–26 and Props. 4.1.20–4.1.22 pp. 30–32.

Proof: the satisfied points of `A` lie in one concordance class `C` (subtask #1015) and number
`maxConc A` (`satisfied_card_eq_maxConc`, #989); walkers are unsatisfied, so they lie in
`C \ W`. Some concordance class of `B` holds at least `|C \ W| + |W|` points (subtask #1016:
the walkers land in a heaviest external class), and `W` is nonempty, so `maxConc A < maxConc B`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 67–68, Props. 4.1.20–4.1.22 pp. 30–32 | `many_link_unlocked_maxConc` | PROVED (from `satisfied_card_eq_maxConc` #989, `satisfied_sub_concordanceClass` #1015, `many_link_unlocked_grow` #1016, all sorry-free; under the amended finishSet guard `FinishOverride`, a documented deviation, #732 ruling 23 Nov 2026) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_unlocked_maxConc {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hu : ¬ IsLocked A) : maxConc A < maxConc B := by
  obtain ⟨y, hy, hgrow⟩ := many_link_unlocked_grow hn h hm hg hp ha hb hsep hu
  obtain ⟨-, hv, hsec, hW, -⟩ : A.card = n ∧ IsValid A ∧ (∀ x ∈ A, OnSEC A x) ∧
      (stdWalker A).Nonempty ∧ B = nextS stdWalker stdFinish A := h
  obtain ⟨x0, hx0, hsub⟩ := satisfied_sub_concordanceClass hv hsec ha
  have hsat := satisfied_card_eq_maxConc hv hsec ha
  have hsubW : A.filter (Satisfied A) ⊆ concordanceClass A x0 \ stdWalker A := by
    intro z hz
    exact Finset.mem_sdiff.2
      ⟨hsub hz, fun hw => hg.walkers_unsatisfied z hw (Finset.mem_filter.1 hz).2⟩
  have h1 := Finset.card_le_card hsubW
  have h2 := hgrow x0 hx0
  have h3 : 0 < (stdWalker A).card := Finset.card_pos.2 hW
  have h4 : (concordanceClass B y).card ≤ maxConc B :=
    Finset.le_sup (f := fun x => (concordanceClass B x).card) hy
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
