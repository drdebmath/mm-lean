module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairExists
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairEq

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case: uniqueness of the antipodal finish pair

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 pp. 68-69 (first bullet of the
locked part), with the finish-set definition p. 30 and Proposition 4.1.18. Subtask of #1013.
`M = manyLinkMiddle A`, `P = principalReloc M`, `T = E(M) ∪ P`.

The `∃!` is assembled here from existence (`mllb_pair_exists`, #1050) and uniqueness
(`mllb_pair_eq`, #1051); both subtask files are sorry-free, so the `∃!` is proved outright.

| Source | Lean name | Status |
| --- | --- | --- |
| finish set p. 30 (Bi-aperiodic branch), Lemma 5.3.12 p. 69 | `mllb_pair_unique` | PROVED (via `mllb_pair_exists` #1050 and `mllb_pair_eq` #1051) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem mllb_pair_unique {n : ℕ} (hn : 5 < n) {A B : Finset P}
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
    ∃! R', IsRelocation (manyLinkMiddle A) R' ∧ R'.card = 2 ∧
      (∀ x ∈ R', ∀ y ∈ R', x ≠ y → Antipodal (manyLinkMiddle A) x y) ∧
      IsAnalogyClass (extPts (manyLinkMiddle A) ∪ R') R' := by
  obtain ⟨R, hRp⟩ := mllb_pair_exists hn h hm hg hp hl hc hsep hR hB hbi hLU hnu
  exact ⟨R, hRp, fun R' hR' => mllb_pair_eq hn h hm hg hp hl hc hsep hR hB hbi hLU hnu hR' hRp⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
