module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRelocationOrder

@[expose] public section

/-!
# The intermediate set is order-isomorphic to its prime set

Source: Flocchini2017Uniform.arxiv.pdf, target definition p. 25 (S' = E(S) u P for Ready S), Lemma 5.3.11 pp. 66-67. Subtask of #1074.

`manyLinkMiddle A` is Valid and Ready (`ManyLinkRadialFacts`), so its prime set is
`E(M) ∪ principalReloc M`; the principal relocation is a relocation of `I(M)`, and the existence
part of Proposition 4.1.20 (`fro_finish_corr`, also `fs_corr_of_reloc`; sorting the points of each occupied sector) gives
an order isomorphism `M → E(M) ∪ principalReloc M` that is the identity on `E(M)`.

| Source | Lean name | Status |
| --- | --- | --- |
| p. 25 (order iso S -> S' fixing E(S)) | `many_link_middle_sigma` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_middle_sigma {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A))) :
    ∃ σ, IsOrderIso (manyLinkMiddle A) (primeSet (manyLinkMiddle A)) σ ∧
      ∀ x ∈ extPts (manyLinkMiddle A), σ x = x := by
  have _ := hn.le
  have _ := h.2.1
  obtain ⟨g, hg, -⟩ := fro_finish_corr hm.valid hp.1
  have hprime : primeSet (manyLinkMiddle A) =
      extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A) := by
    unfold primeSet; simp only [hm.ready, ite_true]
  refine ⟨fun x => if x ∈ extPts (manyLinkMiddle A) then x else g x, hprime ▸ hg, ?_⟩
  intro x hx
  simp only [hx, ite_true]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
