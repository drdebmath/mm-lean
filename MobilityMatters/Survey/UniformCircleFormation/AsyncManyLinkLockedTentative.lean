module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentUniBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentSym
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentAsym

@[expose] public section

/-!
# The tentative finish set of a locked many-robot link is the principal relocation

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 pp. 68–69 (first three paragraphs
of the proof), with the definitions of target (pp. 25–26) and tentative finish set (pp. 29–30).
Subtask of #985. `A` is locked, Valid, on `SEC`, `M = manyLinkMiddle A` has the walkers at
their anti-footprints, `P = principalReloc M`. If `P` is a proper subset of an analogy class of
`E(M) ∪ P`, the first clause of `tentativeFinish` returns `P`. If `A` is Uni-aperiodic and
`E(M) ∪ P` is Bi-aperiodic, the single target of the single internal point is the point of `P` on
the axis. Otherwise the walker targets are not a relocation of `I(M)` (symmetric case: the walkers
could reach their targets in `A`; asymmetric case: the walker could reach its own target), so the
last clause returns `P`.

Proof here: the case split over the three clauses of `tentativeFinish`; the three geometric cases
are the subtasks #1033 (`many_link_tentative_uni_bi`), #1034 (`many_link_tentative_sym`) and
#1035 (`many_link_tentative_asym`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 pp. 68–69 | `many_link_locked_tentative` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_locked_tentative {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e) :
    tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A) := by
  by_cases hnp : ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C
  · unfold tentativeFinish
    exact ite_eq_left hnp
  unfold tentativeFinish
  rw [ite_eq_right hnp]
  by_cases hUB : alphaMin A ≠ betaMin A ∧
      IsBiAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
  · have he := many_link_tentative_uni_bi hn h hm hg hp hl hc hsep hnp hUB.1 hUB.2
    split_ifs
    · exact he
    · rfl
  have hnr : ¬ IsRelocation (manyLinkMiddle A)
      ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) := by
    by_cases ha : HasAxis A
    · exact many_link_tentative_sym hn h hm hg hp hl hc hsep hnp ha hUB
    · exact many_link_tentative_asym hn h hm hg hp hl hc hsep hnp ha hUB
  exact ite_eq_right hnr

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
