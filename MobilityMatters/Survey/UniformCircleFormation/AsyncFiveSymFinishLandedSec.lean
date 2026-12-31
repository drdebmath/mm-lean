module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameReloc

@[expose] public section

/-!
# Five robots, Bi finish: the landed set keeps SED(A)

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_sym_finish_landed_sec` | PROVED |

Proof: `A` lies on `SEC`, so it is Waiting; its walkers are non-empty, so it has more than one
analogy class (`fiveWalker_none`) and the walkers form a movable class (`fiveWalker_movable`).
The radial move to `SEC/3` keeps the centre and gives `extPts M = A \ W`
(`movable_class_radial_geometry`), hence also the radius. Every point of `B = extPts M ∪ R` lies
on `SEC(M)` (`fc_ext_mem`, `fr_reloc_onSEC`) and `extPts M ⊆ B`, so `SED(B) = SED(M)`
(`ft_center_radius`). The axis, guard, card, antipodality, class and perpendicularity hypotheses
are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Five robots, Bi finish: the landed set `B` keeps the smallest enclosing disk of `A`.

Hypotheses: `h : ValidChainLink fiveWalker fiveFinish 5 A B` says `A` has five robots, `A` is valid (`IsValid A`), every robot of `A` lies on `SEC(A)`, the walkers `fiveWalker A` are non-empty and `B = nextS fiveWalker fiveFinish A`. `hB` and `hrel` say that `B` is the exterior points of the walker-moved set `M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)` together with a relocation `R` of `M`. The other hypotheses are: `hvA`, `hvB` (`v` is an axis of `A` and of `B`), `hguard` (the Bi finish case `FiveBiFinishCase` holds for the principal relocation of `M`), and the constraints on `R`: `hcard` (two points), `hanti` (distinct points are antipodal in `M`), `hcl` (`R` is an analogy class of `B`) and `hperp` (`R` is perpendicular to `v` at `center A`). None of `hvA`, `hvB`, `hguard`, `hcard`, `hanti`, `hcl`, `hperp` is used in the proof; the positive radius of `SEC(A)` comes from the validity component of `h` (`ft_radius_pos`).

Result: `center B = center A` and `radius B = radius A`. The proof shows `A` is Waiting with more than one analogy class, so the walkers form a movable class; the radial move keeps the centre and gives `extPts M = A \ walkers`, hence the radius. All points of `B` lie on `SEC(M)` and contain `extPts M`, so `SED(B) = SED(M)`.

Source: Flocchini2017Uniform, Thm 5.4.3, pp. 74–75. -/
theorem five_sym_finish_landed_sec {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    {R : Finset P}
    (hB : B = extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪ R)
    (hrel : IsRelocation ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) R)
    (hcard : R.card = 2)
    (hanti : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Antipodal ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) x y)
    (hcl : IsAnalogyClass B R)
    (hperp : ∀ x ∈ R, dot v (x - center A) = 0) :
    center B = center A ∧ radius B = radius A := by
  have _u1 := hvA
  have _u2 := hvB
  have _u3 := hguard
  have _u4 := hcard
  have _u5 := hanti
  have _u6 := hcl
  have _u7 := hperp
  obtain ⟨hA5, hAv, hsec, hWne, -⟩ := h
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAwait : IsWaiting A := by
    refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
    · have hd : dist x (center A) = radius A := hsec x hx
      unfold InInt3 at hlt
      linarith [(ft_radius_pos hAv)]
    · exact False.elim ((fc_int_mem hx).2 (hsec x (fc_int_mem hx).1))
  have hk : 1 < numClasses A := by
    have hpos : 0 < numClasses A := by
      show 0 < (A.image (mu A)).card
      exact Finset.card_pos.2 (hAne.image _)
    by_contra hk
    have hw := hWne
    rw [fiveWalker_none A hA5 hAv hAwait (by omega)] at hw
    exact Finset.not_nonempty_empty hw
  have hM := fiveWalker_movable A hA5 hAv hAwait hsec hk
  obtain ⟨-, -, -, hcen, -, -, -, -, -, -, hext, -⟩ :=
    movable_class_radial_geometry hAv hsec hM
  set W := fiveWalker A with hWdef
  set M := (A \ W) ∪ W.image (antiFoot A) with hMdef
  have hWsub : W ⊆ A := by
    obtain ⟨x, -, hx⟩ := hM.1
    rw [hx]
    exact Finset.filter_subset _ _
  have hEne : (A \ W).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hM.2.1 (Finset.Subset.antisymm hWsub hsub)
  have hrM : radius M = radius A := by
    obtain ⟨e, he⟩ := hEne
    have h1 : OnSEC M e := (fc_ext_mem (show e ∈ extPts M by rw [hext]; exact he)).2
    have h2 : dist e (center A) = radius A := hsec e (Finset.mem_sdiff.1 he).1
    unfold OnSEC at h1
    rw [hcen] at h1
    linarith
  have hMne : M.Nonempty := by
    obtain ⟨e, he⟩ := hEne
    exact ⟨e, Finset.mem_union_left _ he⟩
  have hBM := ft_center_radius (T := B) hMne
    (by rw [hB]; exact Finset.subset_union_left)
    (by
      intro t ht
      rw [hB] at ht
      rcases Finset.mem_union.1 ht with ht | ht
      · exact (fc_ext_mem ht).2
      · exact fr_reloc_onSEC hrel ht)
  exact ⟨hBM.1.trans hcen, hBM.2.trans hrM⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
