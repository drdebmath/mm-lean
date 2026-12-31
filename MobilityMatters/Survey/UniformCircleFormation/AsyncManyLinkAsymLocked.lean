module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.Shared.SatisfiedConcordance

@[expose] public section

/-!
# Locked asymmetric step: the heaviest concordance class does not shrink

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.11 pp. 67–68, with the target
definition pp. 25–26 and concordance p. 22. Subtask #991 of #984.

For a Valid set `A` on its `SEC` without axes the satisfied points are the fixed points of the
order isomorphism onto the regular `n`-gon; they lie in one concordance class and their number is
`maxConc A` (`satisfied_card_eq_maxConc`). Every walker is unsatisfied, so this heaviest class
consists of non-walkers, which stay in `B` and keep their mutual concordance
(`ManyLinkRelocationFacts.concordant`). Hence `B` has a concordance class at least as large.
The proof does not use the lock, `hsep`, `hp` or `hb`: the inequality holds for every many-link
step satisfying the relocation facts.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 67–68, Props. 4.1.20–4.1.22 pp. 30–32 | `many_link_locked_maxConc` | PROVED (CONDITIONAL: `ManyLinkRelocationFacts` as a hypothesis) |
| §4.1 satisfied points of a Valid set on `SEC` are concordant | `mll_satisfied_conc` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The satisfied points of a Valid set on its `SEC` without axes lie in the concordance class of
any one of them. -/
theorem mll_satisfied_conc {S : Finset P} (hv : IsValid S) (hS : ∀ x ∈ S, OnSEC S x)
    (ha : ¬ HasAxis S) {x0 : P} (hx0 : x0 ∈ S.filter (Satisfied S)) :
    S.filter (Satisfied S) ⊆ concordanceClass S x0 := by
  intro x hx
  obtain ⟨hxS, hsx⟩ := Finset.mem_filter.1 hx
  obtain ⟨hx0S, hsx0⟩ := Finset.mem_filter.1 hx0
  exact Finset.mem_filter.2 ⟨hxS, satisfied_concordant_pair hv hS ha hx0S hxS hsx0 hsx⟩

set_option linter.unusedVariables false in
theorem many_link_locked_maxConc {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hl : IsLocked A) : maxConc A ≤ maxConc B := by
  obtain ⟨-, hAv, hsec, -, -⟩ := h
  have hcard := satisfied_card_eq_maxConc hAv hsec ha
  set F := A.filter (Satisfied A) with hF
  rcases F.eq_empty_or_nonempty with hFe | ⟨x0, hx0⟩
  · rw [← hcard, hFe, Finset.card_empty]; exact Nat.zero_le _
  have hnw : ∀ y ∈ F, y ∈ A \ stdWalker A := by
    intro y hy
    obtain ⟨hyA, hys⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_sdiff.2 ⟨hyA, fun hw => hg.walkers_unsatisfied y hw hys⟩
  have hinB : ∀ y ∈ A \ stdWalker A, y ∈ B := by
    intro y hy
    obtain ⟨hyA, hyw⟩ := Finset.mem_sdiff.1 hy
    have h1 := hg.order.1.mapsTo hyA
    have h2 : manyLinkMap A y = y := by simp [manyLinkMap, hyw]
    rw [h2] at h1
    exact h1
  have hsub := mll_satisfied_conc hAv hsec ha hx0
  have hx0n := hnw x0 hx0
  have hFB : F ⊆ concordanceClass B x0 := by
    intro y hy
    have hyn := hnw y hy
    refine Finset.mem_filter.2 ⟨hinB y hyn, ?_⟩
    exact (hg.concordant x0 hx0n y hyn).1 (Finset.mem_filter.1 (hsub hy)).2
  have hle1 := Finset.card_le_card hFB
  have hle2 : (concordanceClass B x0).card ≤ maxConc B :=
    Finset.le_sup (f := fun x => (concordanceClass B x).card) (hinB x0 hx0n)
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
