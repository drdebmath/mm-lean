module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdWalkers
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdMiddleTarget
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdReloc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdNoMerge
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdFinishSet
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdLanding
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdSatisfied

@[expose] public section

/-!
# Five robots in ASYNC: ordinary walkers land on their targets

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 (ordinary walker selection) | `five_link_sym_unlocked_land_ordinary` | PROVED |

Assembly (route of #1323): the walkers are `walkersOnSEC A` (#2127); the internal points of the
middle set `M` are the walkers' anti-footprints and keep the walkers' targets (#2128); these
targets are a relocation of `M` (#2129). In a proper merger the principal relocation equals
the walker targets (#2130), and otherwise the target relocation is used directly. Thus the
tentative finish set of `M` is the set of walker targets; it is the `n = 5` finish set (#2131);
the finish rule lands each anti-footprint on its target (#2132), which is therefore a point of
`B = extPts M ∪ fiveFinish M (intPts M)`, satisfied in `B` (#2133).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- **Ordinary walkers land on their targets, `n = 5`** (Flocchini2017Uniform, Theorem 5.4.3, pp. 74–75).
In one link `A → B = nextS fiveWalker fiveFinish A` of the ordinary (unlocked) five-robot case, every
walker of `A` has its target in the next configuration `B` and is satisfied there.

Hypotheses: `h` makes `A` a valid configuration of five points on `SEC` with a nonempty `fiveWalker` set
and `B` its image under one chain link; `v` is a direction of a symmetry axis of both `A` and `B`; `ht`
identifies the two target images `A.image (target A)` and `B.image (target B)`; `hfix` keeps the targets
of the non-walkers fixed from `A` to `B`; `hu` says `A` is not locked; `hguard` excludes the Bi-aperiodic
finish case for the middle set `M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)`; `hb`
excludes the Bi-aperiodic walker case for `footSet A`.

Proof route: the walkers are the standard ones (`fsuo_walkers`); the internal points of `M` are exactly
the walkers' anti-footprints and keep the walkers' targets (`fsuo_middle_target`), so the walker targets
form a relocation of `M` (`fsuo_reloc`) and the tentative finish set of `M` is the walker target set (in
the merge case the principal relocation equals it, `fsuo_merge_targets`); the `n = 5` finish set of `M`
is then the walker target set (`fsuo_finishSet`), the finish rule sends each anti-footprint to its
walker's target (`fsuo_landing`), and that target is satisfied in `B` (`fsuo_satisfied`).

Conclusion: for every walker `w ∈ fiveWalker A`, `target A w ∈ B` and `Satisfied B (target A w)`, i.e.
the footprint in `B` of the walker's target is its target in `B`. -/
theorem five_link_sym_unlocked_land_ordinary {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hb : ¬ FiveBiWalkerCase (footSet A)) :
    ∀ w ∈ fiveWalker A, target A w ∈ B ∧ Satisfied B (target A w) := by
  have hW := fsuo_walkers h hvA hb
  obtain ⟨hint, hmid⟩ := fsuo_middle_target h hvA hvB ht hfix hu hguard hb hW
  have hrel := fsuo_reloc h hvA hvB ht hfix hu hguard hb hW
  have himgT : (intPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))).image (target ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) = (fiveWalker A).image (target A) := by
    rw [hint, Finset.image_image]
    exact Finset.image_congr (fun w hw => hmid w hw)
  have htent : tentativeFinish ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = (fiveWalker A).image (target A) := by
    unfold tentativeFinish
    split
    next hmerge => exact fsuo_merge_targets h hvA ht hfix hu hguard hW hmerge
    next _ =>
      rw [← himgT] at hrel
      rw [ite_eq_left hrel, himgT]
  have hF := fsuo_finishSet h hvA hvB ht hfix hu hguard hb hW htent
  have hL := fsuo_landing h hvA hvB ht hfix hu hguard hb hW hF
  have hS := fsuo_satisfied h hvA hvB ht hfix hu hguard hb hW hL
  intro w hw
  refine ⟨?_, hS w hw⟩
  have hB : B = extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪ (intPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))).image (fiveFinish ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) := h.2.2.2.2
  have hmem : antiFoot A w ∈ intPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) := by
    rw [hint]
    exact Finset.mem_image_of_mem _ hw
  rw [hB, ← hL w hw]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
