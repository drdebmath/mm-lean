module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkUnlockedAxisNonFirst

@[expose] public section

/-!
# Unlocked many-link step: the middle prime set has no axis; first finish branch excluded

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 pp. 66–68, finish rules pp. 29–30
(with the `FinishOverride` guard of 24 Nov 2026), Obs. 4.1.15 p. 26. Subtask #1082 of #1070.

`mlug_first_branch_B`: if the principal relocation `P` of `M = manyLinkMiddle A` is a proper
subset of an analogy class of `E(M) ∪ P`, then `tentativeFinish M = P`; `P` is then not an
analogy class, so it cannot be unlocking and `finishSet M = P`; by `finishSet_corr` and
`sro_image_eq` (#758) the landing set is `P \ E(M)` and `B = E(M) ∪ P`.
`mlug_not_first_branch`: a point of `C \ P` is external and a landing point lies in `C`, so they
are analogous in `B`, against `hsep`. `mlug_prime_no_axis`: in the first branch `B = primeSet M`,
so an axis contradicts `hb`; the other branch is the subtask lemma `mlug_axis_nonfirst` (#1104).

| Source | Lean name | Status |
| --- | --- | --- |
| finish rules pp. 29–30, Lemma 5.3.11 p. 67 | `mlug_first_branch_B` | PROVED |
| Lemma 5.3.11 p. 67 (first tentative branch excluded) | `mlug_not_first_branch` | PROVED (`hT` unused) |
| Lemma 5.3.11 p. 67 (S* not symmetric) | `mlug_prime_no_axis` | PROVED (non-first branch via `mlug_axis_nonfirst`, #1104, sorry-free) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- First `tentativeFinish` branch: the finish set is the principal relocation, the landing set
is `P \ E(M)` and `B = E(M) ∪ P`. -/
theorem mlug_first_branch_B {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hm : ManyLinkRadialFacts A)
    (hC : ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C) :
    B = extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A) ∧
      manyLinkLanding A = principalReloc (manyLinkMiddle A) \ extPts (manyLinkMiddle A) := by
  obtain ⟨hcard, -, -, -, hB0⟩ := h
  have hB : B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A := hB0
  set M := manyLinkMiddle A with hMdef
  set T' := extPts M ∪ principalReloc M with hT'
  have htf : tentativeFinish M = principalReloc M := by
    unfold tentativeFinish; rw [ite_eq_left hC]
  have hnotcls : ¬ IsAnalogyClass T' (principalReloc M) := by
    rintro ⟨x, hx, hPx⟩
    obtain ⟨C, ⟨y, -, hCy⟩, hsub⟩ := hC
    have hxP : x ∈ principalReloc M := by rw [hPx]; exact Finset.mem_filter.2 ⟨hx, rfl⟩
    have hxC := hsub.subset hxP
    rw [hCy] at hxC
    have hmu : mu T' x = mu T' y := (Finset.mem_filter.1 hxC).2
    apply hsub.ne
    rw [hPx, hCy]
    unfold analogyClass
    rw [hmu]
  have hfs : finishSet M = principalReloc M := by
    unfold finishSet
    dsimp only
    rw [ite_eq_right]
    · exact htf
    · rw [htf]
      rintro ⟨-, ⟨-, hmov, -⟩, -⟩
      exact hnotcls hmov.1
  have hMcard : M.card = n := by rw [hm.card_eq, hcard]
  obtain ⟨⟨g, hg⟩, -, huniq⟩ := finishSet_corr hn hMcard hm.valid hm.ready
  have hL : manyLinkLanding A = principalReloc M \ extPts M := by
    unfold manyLinkLanding
    rw [← hMdef, sro_image_eq hg huniq, hfs]
  exact ⟨by rw [hB, hL, Finset.union_sdiff_self_eq_union], hL⟩

theorem mlug_prime_no_axis {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hu : ¬ IsLocked A) :
    ¬ HasAxis (primeSet (manyLinkMiddle A)) := by
  intro hT
  by_cases hfirst : ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪
      principalReloc (manyLinkMiddle A)) C ∧ principalReloc (manyLinkMiddle A) ⊂ C
  · obtain ⟨hB, -⟩ := mlug_first_branch_B hn h hm hfirst
    have hpr : primeSet (manyLinkMiddle A) =
        extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A) := by
      unfold primeSet; rw [ite_eq_left hm.ready]
    apply hb
    rw [hB, ← hpr]
    exact hT
  · exact mlug_axis_nonfirst hn h hm hg hp ha hb hsep hu hfirst hT

theorem mlug_not_first_branch {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A) (hb : ¬ HasAxis B)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hu : ¬ IsLocked A) (hT : ¬ HasAxis (primeSet (manyLinkMiddle A))) :
    ¬ ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C := by
  rintro ⟨C, hCcls, hsub⟩
  obtain ⟨hB, hL⟩ := mlug_first_branch_B hn h hm ⟨C, hCcls, hsub⟩
  obtain ⟨y, -, hCy⟩ := hCcls
  obtain ⟨e, heC, heP⟩ := Finset.exists_of_ssubset hsub
  have heC' := heC
  rw [hCy] at heC'
  have heE : e ∈ extPts (manyLinkMiddle A) := by
    rcases Finset.mem_union.1 (Finset.mem_filter.1 heC').1 with h1 | h1
    · exact h1
    · exact absurd h1 heP
  have hLne : (manyLinkLanding A).Nonempty := by
    rw [← hg.landing_image]; exact h.2.2.2.1.image _
  obtain ⟨l, hl⟩ := hLne
  have hl' := hl
  rw [hL] at hl'
  have hlC := hsub.subset (Finset.mem_sdiff.1 hl').1
  rw [hCy] at hlC
  have h1 := (Finset.mem_filter.1 hlC).2
  have h2 := (Finset.mem_filter.1 heC').2
  apply hsep l hl e (by rw [← hm.external]; exact heE)
  rw [hB, h1, h2]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
