module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleAxis
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleCase3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleCase4

@[expose] public section

/-!
# Symmetric unlocked link: target cases 3/4 transfer to the prime set of the intermediate set

Source: Flocchini2017Uniform.arxiv.pdf, target cases 3-4 pp. 25-26, Lemma 5.3.11 pp. 66-67. Subtask of #1074.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 66 (targets preserved from S to S') | `many_link_symmetric_middle_cases` | PROVED (via subtasks #1102 `many_link_symmetric_middle_case3`, #1103 `many_link_symmetric_middle_case4`, #1101 facts; all sorry-free) |

Proof: `HasAxis T` by #1073; then case 3 or case 4 by whether some point of `T` lies on an axis of `T`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_symmetric_middle_cases {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A) {g τ' : P → P} {φ : ℝ}
    (hgo : IsOrderIso A (primeSet (manyLinkMiddle A)) g)
    (hgf : ∀ x ∈ A \ stdWalker A, g x = x)
    (hτ' : IsOrderIso (primeSet (manyLinkMiddle A))
      ((Finset.range (manyLinkMiddle A).card).image
        (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
          (manyLinkMiddle A).card)) τ')
    (hcomp : ∀ x ∈ A, τ' (g x) = target A x) :
    let c := center (manyLinkMiddle A)
    let T := primeSet (manyLinkMiddle A)
    let Tg := (Finset.range (manyLinkMiddle A).card).image
      (polyVertex c (radius (manyLinkMiddle A)) φ (manyLinkMiddle A).card)
    (HasAxis T ∧ (∃ x ∈ T, OnSomeAxis T x) ∧ ∀ x ∈ T, OnSomeAxis T x → τ' x = x) ∨
    (HasAxis T ∧ (¬ ∃ x ∈ T, OnSomeAxis T x) ∧ ∃ v, IsAxis T v ∧
      Tg.image (reflect c v) = Tg ∧ (∀ t ∈ Tg, ¬ OnLine c v t) ∧
      ∀ x ∈ T, (∀ y ∈ T, lineDist c v x ≤ lineDist c v y) →
        τ' x ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) ∧
        ∀ t ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u),
          dist x (τ' x) ≤ dist x t) := by
  intro c T Tg
  have hT : HasAxis T := many_link_symmetric_middle_axis hn h hm hg hp ha hu
  by_cases hx : ∃ x ∈ T, OnSomeAxis T x
  · exact Or.inl ⟨hT, hx, many_link_symmetric_middle_case3 hn h hm hg hp ha hu hgo hgf hτ' hcomp hx⟩
  · exact Or.inr ⟨hT, hx, many_link_symmetric_middle_case4 hn h hm hg hp ha hu hgo hgf hτ' hcomp hx⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
