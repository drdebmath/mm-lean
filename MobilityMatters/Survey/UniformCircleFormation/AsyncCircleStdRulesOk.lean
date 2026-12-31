module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFgRadialAlphaseq
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdFinishCore

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the standard rules satisfy `RulesOk` (n > 5)

Source: [Flocchini2017Uniform] (arXiv version), §4.1 pp. 19-31: definition of `W(S)` p. 29,
Obs. 4.1.19 (via Props. 4.1.16-4.1.18), Props. 4.1.20-4.1.22, and the finish-set stability used in
the proof of Lemma 5.3.10 p. 65. Subtask of #749; one lemma per field of `RulesOk`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-! ## Status

| Source | Lean name | Status |
| --- | --- | --- |
| `W(S)` read on footprints, p. 29 | `stdWalker_foot` | PROVED |
| one analogy class: no walkers, p. 29 | `stdWalker_none` | PROVED |
| Obs. 4.1.19 | `stdWalker_movable` | PROVED (locked case via `locked_unlocking_unsatisfied`, #1059) |
| Prop. 4.1.20 | `stdFinish_corr` | PROVED (via `finishSet_corr`, #1059) |
| Prop. 4.1.22 | `stdFinish_analogous` | PROVED (via `finishSet_corr`, `finishSet_analogous`, #1059) |
| Prop. 4.1.21 | `stdFinish_reach` | PROVED (via `finishSet_corr`, `finishSet_reach`, #1059) |
| proof of Lemma 5.3.10 | `stdFinish_stable` | PROVED (via `finishSet_corr`, `finishSet_stable`, #1059) |

The cited lemmas are those of the leaf `AsyncCircleStdFinishCore` (#1059, Props. 4.1.18-4.1.22
for `finishSet`), now proved without `sorry` (its subtasks #1077-#1079 are done). Closure: 70
files against the budget of 60; the excess comes from the leaf's subtask files (flagged on #1059). Here: footprints of a Valid set have the same disk and analogy
classes (`sro_footSet_cr`, `sro_numClasses_footSet`), `pickClass` picks a class with the required
property (`sro_pickClass`), and `stdFinish` agrees on `I(S)` with every finish correspondence, so
its image is `finishSet S \ E(S)` (`sro_stdFinish_eq`, `sro_image_eq`).
-/

/-! ## Helpers: footprints of Valid sets -/

/-- If `T` has positive `radius T` and `x` satisfies `OnSEC T x` (its distance to `center T` equals `radius T`), then the footprint `foot T x` is `x` itself. -/
theorem sro_foot_self {T : Finset P} (hr : 0 < radius T) {x : P} (h : OnSEC T x) :
    foot T x = x := by
  have h1 : dist x (center T) = radius T := h
  unfold foot
  rw [h1, div_self hr.ne', one_smul]; abel

/-- For a Valid set `S` (`IsValid S`), the footprint set `footSet S` has the same `center` and the same `radius` as `S`. -/
theorem sro_footSet_cr {S : Finset P} (hS : IsValid S) :
    center (footSet S) = center S ∧ radius (footSet S) = radius S := by
  have hr := ft_radius_pos hS
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  refine ft_center_radius hSn ?_ ?_
  · intro e he
    obtain ⟨heS, heo⟩ := fc_ext_mem he
    exact Finset.mem_image.2 ⟨e, heS, sro_foot_self hr heo⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    exact ft_foot_onSEC hr.le (ft_ne_center hS hx)

/-- For a Valid set `S`, the map `foot S` is injective on `S`: two distinct points of `S` never have the same footprint. -/
theorem sro_foot_injOn {S : Finset P} (hS : IsValid S) : Set.InjOn (foot S) (S : Set P) := by
  have hr := ft_radius_pos hS
  intro x hx y hy hxy
  by_contra hne
  apply hS.2.1
  refine ⟨x, hx, y, hy, hne, ?_⟩
  have e1 : foot S x - center S = foot S y - center S := by rw [hxy]
  rw [ft_foot_sub, ft_foot_sub] at e1
  exact Or.inr (Or.inr ⟨_, _, div_pos hr (dist_pos.2 (ft_ne_center hS hx)),
    div_pos hr (dist_pos.2 (ft_ne_center hS hy)), e1⟩)

/-- Moving every point along its own ray from the common centre keeps the clockwise angle
sequences (as `radial_alphaSeq` in `AsyncCircleCautiousEntry`, outside this file's closure). -/
theorem sro_radial_alphaSeq {I S : Finset P} {f : P → P} (hc : center S = center I)
    (_hCI : ¬ IsCoRadial I) (hCS : ¬ IsCoRadial S) (h2 : 2 ≤ I.card)
    (himg : I.image f = S) (hinj : Set.InjOn f (I : Set P))
    (hray : ∀ x ∈ I, ∃ t : ℝ, 0 < t ∧ f x - center I = t • (x - center I)) :
    ∀ x ∈ I, alphaSeq S (f x) = alphaSeq I x := dup_fg_radial_alphaSeq hc _hCI hCS h2 himg hinj hray

/-- The footprints of a Valid set have the same analogy classes. -/
theorem sro_numClasses_footSet {S : Finset P} (hS : IsValid S) :
    numClasses (footSet S) = numClasses S := by
  have hr := ft_radius_pos hS
  have hcr := sro_footSet_cr hS
  have hmu : ∀ x ∈ S, mu (footSet S) (foot S x) = mu S x := by
    intro x hx
    have ha := sro_radial_alphaSeq hcr.1 hS.2.1 (std_footSet_valid hS).1.2.1
      (by have := hS.1; omega) rfl (sro_foot_injOn hS)
      (fun z hz => ⟨_, div_pos hr (dist_pos.2 (ft_ne_center hS hz)), ft_foot_sub z⟩) x hx
    unfold mu betaSeq
    rw [ha]
  have himg : (footSet S).image (mu (footSet S)) = S.image (mu S) := by
    ext m
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, hx, (hmu x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨foot S x, Finset.mem_image_of_mem _ hx, hmu x hx⟩
  unfold numClasses
  rw [himg]

/-! ## Helpers: `pickClass` and the walkers on `SEC` -/

/-- If some point `x ∈ S` has an analogy class `analogyClass S x` satisfying the predicate `Q`, then the class `pickClass S Q` chosen by `pickClass` satisfies `Q`. -/
theorem sro_pickClass {S : Finset P} {Q : Finset P → Prop} (h : ∃ x ∈ S, Q (analogyClass S x)) :
    Q (pickClass S Q) := by
  classical
  unfold pickClass
  split_ifs with hne
  · obtain ⟨x1, hx1, hm⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne.image (mu S)))
    have hx1' := Finset.mem_filter.1 hx1
    convert hx1'.2 using 1
    unfold analogyClass
    rw [hm]
    rfl
  · exfalso
    obtain ⟨x, hx, hq⟩ := h
    exact hne ⟨x, Finset.mem_filter.2 ⟨hx, hq⟩⟩

/-- The class `pickClass S Q` chosen by `pickClass` is a subset of `S`, for every predicate `Q`. -/
theorem sro_pickClass_sub (S : Finset P) (Q : Finset P → Prop) : pickClass S Q ⊆ S := by
  unfold pickClass
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

/-- The set `walkersOnSEC S` is a subset of `S`. -/
theorem sro_walkersOnSEC_sub (S : Finset P) : walkersOnSEC S ⊆ S := by
  unfold walkersOnSEC
  split_ifs
  · exact Finset.empty_subset _
  all_goals exact sro_pickClass_sub _ _

/-! ## Helpers: the standard finish rule from a finish correspondence -/

/-- A point `x` of `S` that is not in `extPts S` lies in `intPts S`. -/
theorem sro_mem_int {S : Finset P} {x : P} (hx : x ∈ S) (hxE : x ∉ extPts S) : x ∈ intPts S := by
  classical
  exact Finset.mem_filter.2 ⟨hx, fun h => hxE (Finset.mem_filter.2 ⟨hx, h⟩)⟩

/-- A point `x` of `intPts S` lies in `S` and is not in `extPts S`. -/
theorem sro_int_mem {S : Finset P} {x : P} (hx : x ∈ intPts S) : x ∈ S ∧ x ∉ extPts S := by
  classical
  exact ⟨(Finset.mem_filter.1 hx).1, fun h => (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 h).2⟩

/-- If `g` is a finish correspondence for `S` with target `F` (`IsFinishCorr S g F`: the map fixing `extPts S` pointwise and sending the other points of `S` by `g` is an order isomorphism onto `extPts S ∪ F`, and each `x ∈ intPts S` has `g x` in the same sector as `x`) and `x ∈ intPts S`, then `g x` lies in `F` and is not in `extPts S`. -/
theorem sro_corr_mem {S F : Finset P} {g : P → P} (hg : IsFinishCorr S g F) {x : P}
    (hx : x ∈ intPts S) : g x ∈ F ∧ g x ∉ extPts S := by
  classical
  obtain ⟨⟨⟨hmaps, hinj, -⟩, -⟩, -⟩ := hg
  obtain ⟨hxS, hxE⟩ := sro_int_mem hx
  have hm := hmaps (Finset.mem_coe.2 hxS)
  simp only [if_neg hxE, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hm
  have hgE : g x ∉ extPts S := by
    intro hgE
    have hgS : g x ∈ S := (Finset.mem_filter.1 hgE).1
    have h := hinj (Finset.mem_coe.2 hgS) (Finset.mem_coe.2 hxS)
      (by simp only [if_pos hgE, if_neg hxE])
    rw [h] at hgE
    exact hxE hgE
  exact ⟨hm.resolve_left hgE, hgE⟩

/-- If `g` is a finish correspondence for `S` with target `F` (`IsFinishCorr S g F`: the map fixing `extPts S` pointwise and sending the other points of `S` by `g` is an order isomorphism onto `extPts S ∪ F`, and each `x ∈ intPts S` has `g x` in the same sector as `x`) and `f ∈ F` is not in `extPts S`, then `f = g x` for some `x ∈ intPts S`. -/
theorem sro_corr_surj {S F : Finset P} {g : P → P} (hg : IsFinishCorr S g F) {f : P}
    (hf : f ∈ F) (hfE : f ∉ extPts S) : ∃ x ∈ intPts S, g x = f := by
  classical
  obtain ⟨⟨⟨-, -, hsurj⟩, -⟩, -⟩ := hg
  obtain ⟨x, hxS, hx⟩ := hsurj (Finset.mem_coe.2 (Finset.mem_union_right _ hf))
  have hxE : x ∉ extPts S := by
    intro hxE
    simp only [if_pos hxE] at hx
    rw [hx] at hxE
    exact hfE hxE
  simp only [if_neg hxE] at hx
  exact ⟨x, sro_mem_int (Finset.mem_coe.1 hxS) hxE, hx⟩

/-- Let `g` be a finish correspondence for `S` with target `finishSet S` (`hg`), and suppose any two such correspondences agree on `intPts S` (`huniq`). Then for `x ∈ intPts S`, `stdFinish S x = g x`. -/
theorem sro_stdFinish_eq {S : Finset P} {g : P → P} (hg : IsFinishCorr S g (finishSet S))
    (huniq : ∀ g g', IsFinishCorr S g (finishSet S) → IsFinishCorr S g' (finishSet S) →
      ∀ x ∈ intPts S, g x = g' x)
    {x : P} (hx : x ∈ intPts S) : stdFinish S x = g x := by
  classical
  have h : ∃! y, ∃ g', IsFinishCorr S g' (finishSet S) ∧ g' x = y :=
    ⟨g x, ⟨g, hg, rfl⟩, fun y ⟨g', hg', hy⟩ => by rw [← hy]; exact huniq g' g hg' hg x hx⟩
  unfold stdFinish
  rw [dif_pos h]
  obtain ⟨g', hg', hy⟩ := Classical.choose_spec h.exists
  rw [← hy]
  exact huniq g' g hg' hg x hx

/-- Under the hypotheses `hg` (a finish correspondence `g` for `S` with target `finishSet S`) and `huniq` (any two such correspondences agree on `intPts S`), the image of `intPts S` under `stdFinish S` equals `finishSet S \ extPts S`. -/
theorem sro_image_eq {S : Finset P} {g : P → P} (hg : IsFinishCorr S g (finishSet S))
    (huniq : ∀ g g', IsFinishCorr S g (finishSet S) → IsFinishCorr S g' (finishSet S) →
      ∀ x ∈ intPts S, g x = g' x) :
    (intPts S).image (stdFinish S) = finishSet S \ extPts S := by
  classical
  ext f
  rw [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [sro_stdFinish_eq hg huniq hx]
    exact sro_corr_mem hg hx
  · rintro ⟨hfF, hfE⟩
    obtain ⟨x, hx, rfl⟩ := sro_corr_surj hg hfF hfE
    exact ⟨x, hx, sro_stdFinish_eq hg huniq hx⟩

/-! ## The seven fields -/

theorem stdWalker_foot {n : ℕ} (hn : 5 < n) : ∀ S : Finset P, S.card = n → IsValid S →
    IsWaiting S → stdWalker S = S.filter fun x => foot S x ∈ stdWalker (footSet S) := by
  intro S _ hS _
  classical
  have hr := ft_radius_pos hS
  have hcr := sro_footSet_cr hS
  have hon : ∀ t ∈ footSet S, OnSEC (footSet S) t := (std_footSet_valid hS).2
  have hfix : ∀ t ∈ footSet S, foot (footSet S) t = t :=
    fun t ht => sro_foot_self (by rw [hcr.2]; exact hr) (hon t ht)
  have hff : footSet (footSet S) = footSet S := by
    show (footSet S).image (foot (footSet S)) = footSet S
    rw [Finset.image_congr (g := id) (fun t ht => hfix t ht), Finset.image_id]
  unfold stdWalker
  apply Finset.filter_congr
  intro x hx
  have hm : foot S x ∈ footSet S := Finset.mem_image_of_mem _ hx
  rw [Finset.mem_filter, hfix _ hm, hff]
  exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩

theorem stdWalker_none {n : ℕ} (hn : 5 < n) : ∀ S : Finset P, S.card = n → IsValid S →
    IsWaiting S → numClasses S = 1 → stdWalker S = ∅ := by
  intro S _ hS _ h1
  classical
  have hnumF := sro_numClasses_footSet hS
  have hw : walkersOnSEC (footSet S) = ∅ := by
    unfold walkersOnSEC
    rw [if_pos (by omega)]
  show S.filter (fun x => foot S x ∈ walkersOnSEC (footSet S)) = ∅
  rw [hw]
  simp

/-- Observation 4.1.19. -/
theorem stdWalker_movable {n : ℕ} (hn : 5 < n) : ∀ S : Finset P, S.card = n → IsValid S →
    IsWaiting S → (∀ x ∈ S, OnSEC S x) → 1 < numClasses S → IsMovable S (stdWalker S) := by
  intro S hcard hS hW hsec hnum
  classical
  have hr := ft_radius_pos hS
  have hfoot : ∀ x ∈ S, foot S x = x := fun x hx => sro_foot_self hr (hsec x hx)
  have hfs : footSet S = S := by
    show S.image (foot S) = S
    rw [Finset.image_congr (g := id) (fun x hx => hfoot x hx), Finset.image_id]
  have hwalk : stdWalker S = walkersOnSEC S := by
    show S.filter (fun x => foot S x ∈ walkersOnSEC (footSet S)) = _
    rw [hfs]
    ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hw⟩
      rwa [hfoot x hx] at hw
    · intro hw
      have hx := sro_walkersOnSEC_sub S hw
      exact ⟨hx, by rwa [hfoot x hx]⟩
  rw [hwalk]
  have hn1 : ¬ numClasses S ≤ 1 := by omega
  unfold walkersOnSEC
  rw [if_neg hn1]
  by_cases hl : IsLocked S
  · rw [if_neg (not_not.2 hl), if_pos (by omega : 5 < S.card)]
    have hQ := sro_pickClass (Q := fun C => IsUnlocking S C ∧ ∃ x ∈ C, ¬ Satisfied S x)
      (locked_unlocking_unsatisfied hn hcard hS hW hsec hl)
    exact hQ.1.2.1
  · rw [if_pos hl]
    obtain ⟨C, hC⟩ : ∃ C, IsImprovable S C := by
      by_contra h
      exact hl ⟨hnum, h⟩
    obtain ⟨x, hx, rfl⟩ := hC.1.1
    exact (sro_pickClass (Q := IsImprovable S) ⟨x, hx, hC⟩).1

/-- Proposition 4.1.20. -/
theorem stdFinish_corr {n : ℕ} (hn : 5 < n) : ∀ S : Finset P, S.card = n → IsValid S →
    IsReady S → IsFinishCorr S (stdFinish S) ((intPts S).image (stdFinish S)) ∧
      ∀ x ∈ intPts S, OnSEC S (stdFinish S x) := by
  intro S hcard hS hR
  classical
  obtain ⟨⟨g, hg⟩, hon, huniq⟩ := finishSet_corr hn hcard hS hR
  have heq : ∀ x ∈ intPts S, stdFinish S x = g x := fun x hx => sro_stdFinish_eq hg huniq hx
  have hfun : Set.EqOn (fun x => if x ∈ extPts S then x else stdFinish S x)
      (fun x => if x ∈ extPts S then x else g x) (S : Set P) := by
    intro x hx
    by_cases hxE : x ∈ extPts S
    · simp only [if_pos hxE]
    · simp only [if_neg hxE]
      exact heq x (sro_mem_int hx hxE)
  rw [sro_image_eq hg huniq]
  refine ⟨⟨?_, fun x hx => (heq x hx) ▸ hg.2 x hx⟩, fun x hx => ?_⟩
  · rw [Finset.union_sdiff_self_eq_union]
    obtain ⟨hbij, hnext⟩ := hg.1
    refine ⟨hbij.congr hfun.symm, fun x hx => ?_⟩
    exact (hfun (Finset.mem_coe.2 (fc_next_mem hx))).trans
      ((hnext x hx).trans (congrArg _ (hfun (Finset.mem_coe.2 hx)).symm))
  · rw [heq x hx]
    exact hon _ (sro_corr_mem hg hx).1

/-- Proposition 4.1.22. -/
theorem stdFinish_analogous {n : ℕ} (hn : 5 < n) : ∀ S : Finset P, S.card = n → IsValid S →
    IsReady S → ∀ x ∈ (intPts S).image (stdFinish S), ∀ y ∈ (intPts S).image (stdFinish S),
      mu (extPts S ∪ (intPts S).image (stdFinish S)) x =
        mu (extPts S ∪ (intPts S).image (stdFinish S)) y := by
  intro S hcard hS hR x hx y hy
  classical
  obtain ⟨⟨g, hg⟩, -, huniq⟩ := finishSet_corr hn hcard hS hR
  rw [sro_image_eq hg huniq] at hx hy ⊢
  rw [Finset.union_sdiff_self_eq_union]
  obtain ⟨hxF, hxE⟩ := Finset.mem_sdiff.1 hx
  obtain ⟨hyF, hyE⟩ := Finset.mem_sdiff.1 hy
  exact finishSet_analogous hn hcard hS hR x hxF y hyF hxE hyE

/-- Proposition 4.1.21, in the form used by Lemma 5.3.10. -/
theorem stdFinish_reach {n : ℕ} (hn : 5 < n) : ∀ S : Finset P, S.card = n → IsValid S →
    IsReady S → (∃ x ∈ intPts S, ¬ OnFinishLine stdFinish S x) →
      ∃ x ∈ intPts S, ¬ OnFinishLine stdFinish S x ∧ ReachesFinish stdFinish S x := by
  intro S hcard hS hR ⟨x0, hx0, hoff⟩
  classical
  obtain ⟨⟨g, hg⟩, -, huniq⟩ := finishSet_corr hn hcard hS hR
  have heq : ∀ x ∈ intPts S, stdFinish S x = g x := fun x hx => sro_stdFinish_eq hg huniq hx
  have hoff' : ¬ SameRay ℝ (x0 - center S) (g x0 - center S) := by
    rw [← heq x0 hx0]; exact hoff
  obtain ⟨x, hx, hnot, hreach⟩ := finishSet_reach hn hcard hS hR g hg ⟨x0, hx0, hoff'⟩
  have htgt : finishTarget stdFinish S x = antiFoot S (g x) := by
    show antiFoot S (stdFinish S x) = _
    rw [heq x hx]
  refine ⟨x, hx, ?_, ?_⟩
  · show ¬ SameRay ℝ (x - center S) (stdFinish S x - center S)
    rw [heq x hx]; exact hnot
  · intro y hy z hz hzx
    rw [htgt] at hy
    exact hreach y hy z hz hzx

/-- Stability of the finish set (proof of Lemma 5.3.10). -/
theorem stdFinish_stable {n : ℕ} (hn : 5 < n) : ∀ S S' : Finset P, S.card = n → S'.card = n →
    IsValid S → IsReady S → IsValid S' → IsReady S' → extPts S' = extPts S →
    (∃ g, IsOrderIso S S' g ∧ (∀ x ∈ extPts S, g x = x) ∧
      ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x)) →
    (intPts S').image (stdFinish S') = (intPts S).image (stdFinish S) := by
  intro S S' hc hc' hS hR hS' hR' hE hg
  classical
  obtain ⟨⟨g, hgc⟩, -, hu⟩ := finishSet_corr hn hc hS hR
  obtain ⟨⟨g', hgc'⟩, -, hu'⟩ := finishSet_corr hn hc' hS' hR'
  rw [sro_image_eq hgc hu, sro_image_eq hgc' hu']
  exact finishSet_stable hn hc hc' hS hR hS' hR' hE hg

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
