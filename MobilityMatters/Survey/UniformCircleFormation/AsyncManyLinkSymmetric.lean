module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymGain

@[expose] public section

/-!
# Preserve symmetric targets and satisfy a new point

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (pp. 66–67), target cases 3–4 (pp. 25–26),
tentative finish and finish sets (pp. 29–30).

The sets `A`, `B` of a standard Valid link lie on `SEC`, so they are not Ready and `primeSet`
is the set itself (`primeSet_eq_of_onSEC`); the target equality follows from a target map of `B` agreeing
with `target A` (#998) and uniqueness of symmetric target maps (#997). The gain follows from the
no-merger exclusion of the first tentative-finish branch and the unlocked finish branch (#999).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–67 | `many_link_symmetric_targets`, `many_link_symmetric_gain` | PROVED (from the supplied radial, final and relocation facts; via #997 `target_eq_of_isTargetMap_axis`, #998 `many_link_symmetric_targetMap`, #999 `many_link_symmetric_noMerge`, `many_link_symmetric_gain_of_noMerge`, all sorry-free) |

Import closure: 81 files (132 raw), over the default 60 through the same-family #999/#1058/#998 chain; accepted by the coordinator ruling of 24 Nov 2026 on #999, inherited by #983.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_symmetric_targets {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (ha : HasAxis A) :
    A.image (target A) = B.image (target B) ∧
      ∀ x ∈ A \ stdWalker A, target A x = target B x := by
  obtain ⟨τ, hτ, himg, hfix⟩ := many_link_symmetric_targetMap hn h hm hg ha
  obtain ⟨v, hv⟩ := ha
  have hBax : HasAxis (primeSet B) := by
    rw [primeSet_eq_of_onSEC hg.valid hg.onSEC]
    exact ⟨v, hg.axes v hv⟩
  have hu := target_eq_of_isTargetMap_axis hg.valid hBax hτ
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← himg]
    exact Finset.image_congr (fun x hx => (hu x hx).symm)
  · have hxB : x ∈ B := by
      have hmap := hg.order.1.mapsTo (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hx).1)
      simpa [manyLinkMap, (Finset.mem_sdiff.mp hx).2] using hmap
    rw [hu x hxB]
    exact (hfix x hx).symm

theorem many_link_symmetric_gain {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e) :
    ∃ l ∈ manyLinkLanding A, Satisfied B l :=
  many_link_symmetric_gain_of_noMerge hn h hm hg hp ha hu
    (many_link_symmetric_noMerge hn h hm hg hp hsep)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
