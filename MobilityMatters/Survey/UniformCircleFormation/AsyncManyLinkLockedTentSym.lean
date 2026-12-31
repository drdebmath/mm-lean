module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentSymTarget
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentSymReach

@[expose] public section

/-!
# Locked symmetric many-robot link: the walker targets are not a relocation

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 pp. 68–69 (first case of the claim
that `T` is not a relocation of `I(S*)`), with targets (pp. 25–26) and the proof of Lemma 5.3.11.
Subtask of #1012. `A` is locked with an axis, `M = manyLinkMiddle A`. `S* = E(M) ∪ principalReloc M`
has the axis of `A` and the targets of `M` are those of `A`; if they formed a relocation of `I(M)`,
the walkers could reach their targets in `A`, so `W(A)` would be improvable, against `IsLocked A`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 pp. 68–69, symmetric case | `many_link_tentative_sym` | PROVED (via subtasks #1105 `many_link_sym_middle_walker_target`, #1106 `many_link_locked_sym_walkers_reach`, both sorry-free) |

The hypotheses `hc`, `hsep`, `hnp`, `hUB` of the fixed stub statement are not used by this case.
Import closure: 78 files (budget 60), the union of the closures of #1105 and #1106.

Proof: by #1105 the image of `I(M) = antiFoot(W)` under `target M` is `W.image (target A)`; by
#1106 every walker then reaches its target in `A`; with `hm.movable` and `hm.some_unsatisfied`,
`W(A)` is improvable, contradicting `IsLocked A`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_tentative_sym {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hnp : ¬ ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C)
    (ha : HasAxis A) (hUB : ¬ (alphaMin A ≠ betaMin A ∧ IsBiAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)))) :
    ¬ IsRelocation (manyLinkMiddle A) ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) := by
  intro hR
  have heq : (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)) =
      (stdWalker A).image (target A) := by
    rw [hm.internal, Finset.image_image]
    exact Finset.image_congr fun w hw =>
      many_link_sym_middle_walker_target hn h hm hg hp ha w hw
  rw [heq] at hR
  exact hl.2 ⟨stdWalker A, hm.movable, hm.some_unsatisfied,
    many_link_locked_sym_walkers_reach hn h hm hl ha hR⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
