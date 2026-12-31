module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairExistsReloc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairExistsValid
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairExistsClass
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairExistsHex

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case: existence of the antipodal finish pair

Source: [Flocchini2017Uniform] (arXiv version), finish-set definition p. 30 (Bi-aperiodic
branch), Proposition 4.1.20 and Lemma 5.3.12 pp. 68-69. Subtask of #1046.
`M = manyLinkMiddle A`, `P = principalReloc M`, `T = E(M) ∪ P`.

| Source | Lean name | Status |
| --- | --- | --- |
| Prop. 4.1.20 / finish set p. 30 (existence), Lemma 5.3.12 p. 69 | `mllb_pair_exists` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem mllb_pair_exists {n : ℕ} (hn : 5 < n) {A B : Finset P}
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
    (hnu : ¬ IsUniAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))) :
    ∃ R', IsRelocation (manyLinkMiddle A) R' ∧ R'.card = 2 ∧
      (∀ x ∈ R', ∀ y ∈ R', x ≠ y → Antipodal (manyLinkMiddle A) x y) ∧
      IsAnalogyClass (extPts (manyLinkMiddle A) ∪ R') R' := by
  obtain ⟨r, v, hrel, hon, hρ, hv, hrv, himg, hlow, hpos, hcard, hrE, hr'E⟩ :=
    mllbe_reloc hn h hm hg hp hl hc hsep hR hB hbi hLU hnu
  have hant : antipode (manyLinkMiddle A) r =
      center (manyLinkMiddle A) - (r - center (manyLinkMiddle A)) := rfl
  have hantSub : antipode (manyLinkMiddle A) r - center (manyLinkMiddle A) =
      -(r - center (manyLinkMiddle A)) := by
    rw [hant]
    abel
  have hEd : ∀ x ∈ extPts (manyLinkMiddle A),
      dist x (center (manyLinkMiddle A)) = radius (manyLinkMiddle A) :=
    fun x hx => (Finset.mem_filter.1 hx).2
  obtain ⟨hSv, hSc, -, hSsec, hSax, hSlow, hS6⟩ :=
    mllbe_valid hρ hEd hon hv hrv himg hlow hpos hcard hrE (by rw [← hant]; exact hr'E)
  have hS'c : antipode (extPts (manyLinkMiddle A) ∪
      {r, center (manyLinkMiddle A) - (r - center (manyLinkMiddle A))}) r =
      center (manyLinkMiddle A) - (r - center (manyLinkMiddle A)) := by
    unfold antipode
    rw [hSc]
  rcases mllbe_class hSv hSsec hS6 (r := r) (v := v) (by simp) (by rw [hS'c]; simp) hSax
      (by rw [hSc]; exact hrv) (by rw [hSc]; exact hSlow) with hcls | hhex
  · have hon' : OnSEC (manyLinkMiddle A) (antipode (manyLinkMiddle A) r) := by
      simpa only [OnSEC, dist_eq_norm, hantSub, norm_neg] using hon
    have hne : r ≠ antipode (manyLinkMiddle A) r := by
      intro heq
      let c := center (manyLinkMiddle A)
      have h1 : r - c = -(r - c) :=
        (congrArg (fun x : P => x - c) heq).trans hantSub
      have h2 : (2 : ℝ) • (r - c) = 0 := by
        rw [two_smul]
        exact (congrArg (fun x : P => r - c + x) h1).trans (add_neg_cancel _)
      have h0 : r - c = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
      have hd : dist r c = radius (manyLinkMiddle A) := hon
      rw [dist_eq_norm, h0, norm_zero] at hd
      exact hρ.ne hd
    refine ⟨{r, antipode (manyLinkMiddle A) r}, hrel, Finset.card_pair hne, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨hon, hon', by rw [hant] <;> abel⟩
      · exact ⟨hon', hon, by rw [hant] <;> abel⟩
      · exact absurd rfl hxy
    · rw [hant]
      rw [hS'c] at hcls
      exact hcls
  · exact (mllbe_not_hex hn h hm hg hp hl hc hsep hR hB hbi hLU hnu hrel hon
      (by rw [hant]; exact hSc) (by rw [hant]; exact hhex)).elim

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
