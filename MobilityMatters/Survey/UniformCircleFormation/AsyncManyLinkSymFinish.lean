module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoIsoUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleAxis
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleTargetMap
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymRelocSatisfied
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymLandingCorr

@[expose] public section

/-!
# Symmetric unlocked link: walker targets become the finish set

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (pp. 66–67), target cases 3–4 (pp. 25–26),
tentative finish and finish sets (pp. 29–30), Proposition 4.1.20 (finish correspondence).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 66 (targets preserved from S to S') | `many_link_symmetric_middle_target` | PROVED (from #1073 `many_link_symmetric_middle_axis`, #1074 `many_link_symmetric_middle_targetMap`, #997 `target_eq_of_isTargetMap_axis`, all proved) |
| Lemma 5.3.11 p. 67, finish set p. 30 (finish branch keeps the targets) | `many_link_symmetric_finish_keep` | PROVED (from `many_link_symmetric_middle_target` above and #1075 `many_link_symmetric_reloc_satisfied`, proved) |
| Lemma 5.3.11 p. 67, Prop. 4.1.20 (each walker lands on its own target) | `many_link_symmetric_landing_target` | PROVED (from #1076 `many_link_symmetric_landing_corr`, proved) |

`finish_keep` is proved against `finishSet` with the `FinishOverride` guard (hub #984 deviation,
landed 24 Nov 2026): `|M| = n > 5`, the tentative set is the target image of `I(M)` by
`middle_target`, and every walker target is satisfied in `E(M) ∪ R` (#1075), so the override is off.
`landing_target`: the walker-target correspondence of #1076 is a finish correspondence, and any two
finish correspondences agree, being order isomorphisms that fix a point of `E(M)` (`msf_iso_unique`),
so the uniqueness test inside `stdFinish` passes and returns the walker target.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane


/-- Two clockwise order isomorphisms of a non-co-radial set `S` onto `T` that agree at one
point `e ∈ S` agree on all of `S`: both send the clockwise sequence from `e` to the clockwise
sequence of `T` from their common image. Used in `many_link_symmetric_landing_target` to show
that any two finish correspondences of `manyLinkMiddle A` agree, as both fix a point of `E(M)`. -/
theorem msf_iso_unique {S T : Finset P} (hC : ¬ IsCoRadial S) {f g : P → P}
    (hf : IsOrderIso S T f) (hg : IsOrderIso S T g) {e : P} (he : e ∈ S) (hfe : f e = g e) :
    ∀ x ∈ S, f x = g x := by
  exact ucf_iso_unique hC hf hg he hfe

/-- Flocchini2017Uniform, Lemma 5.3.11 p. 66 (symmetric unlocked link, `n > 5`): every walker `w`
of `A` has the same target at its anti-footprint in the intermediate set `manyLinkMiddle A` as at
`w` in `A`. The target map of #1074 sends anti-footprints to walker targets, and it is the target
of `manyLinkMiddle A` by the uniqueness of symmetric target maps (#997), using the axis of
`primeSet (manyLinkMiddle A)` from #1073. -/
theorem many_link_symmetric_middle_target {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A) :
    ∀ w ∈ stdWalker A, target (manyLinkMiddle A) (antiFoot A w) = target A w := by
  intro w hw
  obtain ⟨τ, hτ, hτw⟩ := many_link_symmetric_middle_targetMap hn h hm hg hp ha hu
  have hmem : antiFoot A w ∈ manyLinkMiddle A := by
    unfold manyLinkMiddle
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  rw [target_eq_of_isTargetMap_axis hm.valid (many_link_symmetric_middle_axis hn h hm hg hp ha hu)
    hτ _ hmem, hτw w hw]

/-- Flocchini2017Uniform, Lemma 5.3.11 p. 67, finish set p. 30 (symmetric unlocked link, `n > 5`):
if the tentative finish set of `manyLinkMiddle A` is the image of the walkers under `target A`,
then the finish set is that image. The `FinishOverride` guard is off: the middle set has `n > 5`
points, the target image of `I(M)` is the same set (`many_link_symmetric_middle_target`), and each
of its points is satisfied in `E(M) ∪ R` (#1075). -/
theorem many_link_symmetric_finish_keep {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A)
    (hT : tentativeFinish (manyLinkMiddle A) = (stdWalker A).image (target A)) :
    finishSet (manyLinkMiddle A) = (stdWalker A).image (target A) := by
  have hX := many_link_symmetric_middle_target hn h hm hg hp ha hu
  have himgT : (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)) =
      (stdWalker A).image (target A) := by
    rw [hm.internal, Finset.image_image]
    exact Finset.image_congr (fun w hw => hX w hw)
  have hsat := many_link_symmetric_reloc_satisfied hn h hm hg hp ha hu hT
  have hno : ¬ FinishOverride (manyLinkMiddle A) ((stdWalker A).image (target A)) := by
    rintro (hc | hne | ⟨x, hx, hns⟩)
    · rw [hm.card_eq, h.1] at hc; omega
    · exact hne himgT.symm
    · exact hns (hsat x hx)
  simp only [finishSet, hT]
  rw [ite_eq_right (fun hc => hno hc.2.2)]

/-- Flocchini2017Uniform, Lemma 5.3.11 p. 67 and Prop. 4.1.20 (symmetric unlocked link, `n > 5`):
if the finish set of `manyLinkMiddle A` is the image of the walkers under `target A`, then
`stdFinish` sends the anti-footprint of each walker `w` to `target A w`. The walker-target
correspondence of #1076 is a finish correspondence, any two finish correspondences agree
(`msf_iso_unique`, at a point of `E(M)`), so the uniqueness test inside `stdFinish` passes and
returns the walker target. -/
theorem many_link_symmetric_landing_target {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hu : ¬ IsLocked A)
    (hF : finishSet (manyLinkMiddle A) = (stdWalker A).image (target A)) :
    ∀ w ∈ stdWalker A, stdFinish (manyLinkMiddle A) (antiFoot A w) = target A w := by
  intro w hw
  obtain ⟨g, hg0, hgw⟩ := many_link_symmetric_landing_corr hn h hm hg hu hF
  have hWsub : ∀ x ∈ stdWalker A, x ∈ A := fun x hx => (Finset.mem_filter.mp hx).1
  obtain ⟨-, hWne, -, -⟩ := hm.movable
  have hssub : stdWalker A ⊂ A :=
    Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => hWsub x hx, hWne⟩
  obtain ⟨e, heA, heW⟩ := Finset.exists_of_ssubset hssub
  have heE : e ∈ extPts (manyLinkMiddle A) := by
    rw [hm.external]; exact Finset.mem_sdiff.mpr ⟨heA, heW⟩
  have hx : antiFoot A w ∈ intPts (manyLinkMiddle A) := by
    rw [hm.internal]; exact Finset.mem_image_of_mem _ hw
  have hxE : antiFoot A w ∉ extPts (manyLinkMiddle A) :=
    fun he => (fc_int_mem hx).2 (fc_ext_mem he).2
  have huniq : ∃! y, ∃ g', IsFinishCorr (manyLinkMiddle A) g' (finishSet (manyLinkMiddle A)) ∧
      g' (antiFoot A w) = y := by
    refine ⟨g (antiFoot A w), ⟨g, hg0, rfl⟩, ?_⟩
    rintro y ⟨g', hg', rfl⟩
    have := msf_iso_unique hm.valid.2.1 hg'.1 hg0.1 (fc_ext_mem heE).1
      (by simp only [ite_eq_left heE]) (antiFoot A w) (fc_int_mem hx).1
    simpa only [ite_eq_right hxE] using this
  have hst : stdFinish (manyLinkMiddle A) (antiFoot A w) = Classical.choose huniq.exists :=
    dite_eq_left huniq
  rw [hst, ← hgw w hw]
  exact huniq.unique (Classical.choose_spec huniq.exists) ⟨g, hg0, rfl⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
