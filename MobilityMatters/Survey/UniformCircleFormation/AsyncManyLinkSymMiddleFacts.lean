module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Symmetric unlocked link: axes of A pass to the prime set; target cases of A

Source: Flocchini2017Uniform.arxiv.pdf, target cases 3-4 pp. 25-26, Lemma 5.3.11 pp. 66-67. Subtask of #1093.

`many_link_symmetric_middle_axis_of`: the reflection in an axis `v` of `A` is a frame fixing `A`;
it fixes the walkers (an analogy class), commutes with the anti-footprint, hence fixes
`M = manyLinkMiddle A`, `E(M)` and the principal relocation of `M`; so it fixes
`T = primeSet M = E(M) ∪ P(M)`, whose centre is that of `M`, i.e. of `A`.

`many_link_symmetric_middle_target_cases`: a target map `ρ` of `A` exists (otherwise
`target A = id`, and since `foot A x = x` on `SEC` every walker would be satisfied, against
`hm.some_unsatisfied`). As `I(A) = ∅`, `primeSet A = A` and its `σ` is the identity on `A`, so
`target A = τ'_A` on `A`. `HasAxis A` excludes target cases 1-2, and the polygon of `τ'_A` is
`A.image (target A)`, which is also the image of `τ' ∘ g` (`hgo`, `hτ'`, `hcomp`), i.e. the
given `Tg`; the centre of `M` is that of `A`. Cases 3-4 of `ρ` are then the two disjuncts.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 p. 66 (axes of S kept in S') | `many_link_symmetric_middle_axis_of` | PROVED |
| target cases 3-4 pp. 25-26 for A | `many_link_symmetric_middle_target_cases` | PROVED |
| same two results without `hu` (lock-free, used by #1105) | `many_link_symmetric_middle_axis_of_lf`, `many_link_symmetric_middle_target_cases_lf` | PROVED |

The hypotheses `hn`, `hg`, `ha`, `hu` of the first theorem and `hn`, `hg`, `hp`, `hu`, `hgf` of the
second (fixed stub) are not needed by these proofs.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Lock-free form of Lemma 5.3.11 (Flocchini2017Uniform, pp. 66-67), axes part: for a standard
Valid link `A → B` and an axis `v` of `A`, the prime set `E(M) ∪ P(M)` of the intermediate set
`M = manyLinkMiddle A` has the same centre as `A` and keeps `v` as an axis. The reflection in `v`
is a frame fixing `A`, the walkers, `M`, `E(M)` and the principal relocation of `M`. The
hypotheses `hn`, `hg`, `ha` are not used. Used by the case 3 and case 4 files and by the locked
tentative symmetric target file. -/
theorem many_link_symmetric_middle_axis_of_lf {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) {v : P} (hv : IsAxis A v) :
    center (primeSet (manyLinkMiddle A)) = center A ∧ IsAxis (primeSet (manyLinkMiddle A)) v := by
  classical
  obtain ⟨-, hAv, -, -, -⟩ := h
  obtain ⟨hv0, hAx⟩ := hv
  have hs : dot v v ≠ 0 := by
    rw [← inner_eq_dot]
    exact inner_self_ne_zero.2 hv0
  let F := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)
  have hFe : F.toLocal = reflect (center A) v := funext (mlgRef_reflect hs)
  have hFA : A.image F.toLocal = A := by
    rw [hFe]
    exact hAx
  have hne : A.Nonempty := Finset.card_pos.1 (by have := hAv.1; omega)
  have hC := hAv.2.1
  obtain ⟨w, hw, hWw⟩ := hm.movable.1
  have hW : (stdWalker A).image F.toLocal = stdWalker A := by
    have hmu := mu_frame F hne hC hw
    rw [hFA] at hmu
    have hclass := analogyClass_frame F hne hC hw
    rw [hFA] at hclass
    have he : analogyClass A (F.toLocal w) = analogyClass A w := by
      unfold analogyClass
      rw [hmu]
    rw [hWw, ← hclass, he]
  have hanti : ∀ z, antiFoot A (F.toLocal z) = F.toLocal (antiFoot A z) := by
    intro z
    have he := antiFoot_frame F hne z
    rwa [hFA] at he
  have hM : (manyLinkMiddle A).image F.toLocal = manyLinkMiddle A := by
    have hI : ((stdWalker A).image (antiFoot A)).image F.toLocal =
        ((stdWalker A).image F.toLocal).image (antiFoot A) := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro z _
      simp only [Function.comp, hanti]
    unfold manyLinkMiddle
    rw [Finset.image_union, hI, hW]
    congr 1
    rw [Finset.image_sdiff _ _ (frame_injective F), hFA, hW]
  have hMne : (manyLinkMiddle A).Nonempty :=
    Finset.card_pos.1 (by rw [hm.card_eq]; have := hAv.1; omega)
  have hE : (extPts (manyLinkMiddle A)).image F.toLocal = extPts (manyLinkMiddle A) := by
    have he := extPts_frame F hMne
    rw [hM] at he
    exact he.symm
  have hR : (principalReloc (manyLinkMiddle A)).image F.toLocal =
      principalReloc (manyLinkMiddle A) := by
    have he := std_principalReloc_frame F hm.valid
    rw [hM] at he
    exact he.symm
  have hTon : ∀ t ∈ extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A),
      OnSEC (manyLinkMiddle A) t := by
    obtain ⟨f, hf, he⟩ := hp.1
    rw [he]
    exact fc_union_onSEC hf
  have hTc : center (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) =
      center (manyLinkMiddle A) :=
    (ft_center_radius hMne Finset.subset_union_left hTon).1
  unfold primeSet
  simp only [hm.ready, ite_true]
  refine ⟨hTc.trans hm.center_eq, hv0, ?_⟩
  rw [hTc, hm.center_eq, ← hFe, Finset.image_union, hE, hR]

/-- Lemma 5.3.11 (Flocchini2017Uniform, pp. 66-67), axes part, in the stub form with the
unlocked hypothesis `hu`: an axis `v` of `A` is an axis of `primeSet (manyLinkMiddle A)`, whose
centre is that of `A`. Follows from `many_link_symmetric_middle_axis_of_lf`; `hu` is not used. -/
theorem many_link_symmetric_middle_axis_of {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A) {v : P} (hv : IsAxis A v) :
    center (primeSet (manyLinkMiddle A)) = center A ∧ IsAxis (primeSet (manyLinkMiddle A)) v :=
  many_link_symmetric_middle_axis_of_lf hn h hm hg hp ha hv

/-- Lock-free form of the target cases 3-4 (Flocchini2017Uniform, pp. 25-26) for `A` in a
symmetric standard Valid link. A target map of `A` exists, and the target of `A` equals its
point-target correspondence on `A`, because `primeSet A = A`. If `τ' ∘ g` agrees with `target A`
on `A`, the regular polygon `Tg` of `τ'` is the target image of `A`, centred at the centre of
`A`. `HasAxis A` rules out cases 1-2, so either some point of `A` lies on an axis and every such
point is its own target (case 3), or no point does and the target of each point nearest an axis
`v` is a nearest point of `Tg` to `v` (case 4). The hypotheses `hn`, `hg`, `hp`, `hgf` are not
used. Used by the case 3 and case 4 files. -/
theorem many_link_symmetric_middle_target_cases_lf {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A)
    {g τ' : P → P} {φ : ℝ}
    (hgo : IsOrderIso A (primeSet (manyLinkMiddle A)) g)
    (hgf : ∀ x ∈ A \ stdWalker A, g x = x)
    (hτ' : IsOrderIso (primeSet (manyLinkMiddle A))
      ((Finset.range (manyLinkMiddle A).card).image
        (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
          (manyLinkMiddle A).card)) τ')
    (hcomp : ∀ x ∈ A, τ' (g x) = target A x) :
    let c := center (manyLinkMiddle A)
    let Tg := (Finset.range (manyLinkMiddle A).card).image
      (polyVertex c (radius (manyLinkMiddle A)) φ (manyLinkMiddle A).card)
    ((∃ x ∈ A, OnSomeAxis A x) ∧ ∀ x ∈ A, OnSomeAxis A x → target A x = x) ∨
    ((¬ ∃ x ∈ A, OnSomeAxis A x) ∧ ∃ v, IsAxis A v ∧
      Tg.image (reflect c v) = Tg ∧ (∀ t ∈ Tg, ¬ OnLine c v t) ∧
      ∀ x ∈ A, (∀ y ∈ A, lineDist c v x ≤ lineDist c v y) →
        target A x ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) ∧
        ∀ t ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u),
          dist x (target A x) ≤ dist x t) := by
  classical
  obtain ⟨-, hAv, hsec, -, -⟩ := h
  have hr := ft_radius_pos hAv
  have hfoot : ∀ x ∈ A, foot A x = x := fun x hx => mlg_foot_self hr (hsec x hx)
  -- a target map of `A` exists, since some walker is unsatisfied
  have hex : ∃ τ, IsTargetMap A τ := by
    by_contra hno
    obtain ⟨x, hxW, hns⟩ := hm.some_unsatisfied
    have hxA : x ∈ A := (Finset.mem_filter.1 hxW).1
    apply hns
    unfold Satisfied target
    simp only [hno, ↓reduceDIte]
    exact hfoot x hxA
  have htg : ∀ x, target A x = Classical.choose hex x := by
    intro x
    unfold target
    simp only [hex, ↓reduceDIte]
  -- `primeSet A = A`
  have hextA : extPts A = A := Finset.filter_true_of_mem hsec
  have hintA : intPts A = ∅ := Finset.filter_false_of_mem (fun x hx hn' => hn' (hsec x hx))
  have hTA : primeSet A = A := by
    unfold primeSet
    split_ifs with hRd
    · have hP : principalReloc A = ∅ := by
        unfold principalReloc
        split_ifs with hP
        · obtain ⟨⟨f, -, hRf⟩, -⟩ := Classical.choose_spec hP
          rw [hRf, hintA, Finset.image_empty]
        · rfl
      rw [hextA, hP, Finset.union_empty]
    · unfold footSet
      rw [Finset.image_congr (g := id) (fun x hx => hfoot x hx), Finset.image_id]
  obtain ⟨σ, φA, τA, hσ, hσe, hτA, hρτ, hcases⟩ := Classical.choose_spec hex
  rw [hTA] at hτA hcases
  rw [hextA] at hσe
  have htA : ∀ x ∈ A, target A x = τA x := by
    intro x hx
    rw [htg, hρτ x hx, hσe x hx]
  have hTgA : A.image (target A) =
      (Finset.range A.card).image (polyVertex (center A) (radius A) φA A.card) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, ← hτA.1.image_eq]
    exact Set.image_congr (fun x hx => htA x hx)
  have hTg : (Finset.range (manyLinkMiddle A).card).image
      (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
        (manyLinkMiddle A).card) = A.image (target A) := by
    apply Finset.coe_injective
    rw [← hτ'.1.image_eq, Finset.coe_image, ← hgo.1.image_eq, Set.image_image]
    exact Set.image_congr (fun x hx => hcomp x hx)
  intro c Tg
  have hc : c = center A := hm.center_eq
  have hTgE : Tg = (Finset.range A.card).image (polyVertex (center A) (radius A) φA A.card) :=
    hTg.trans hTgA
  rw [hTgE, hc]
  rcases hcases with ⟨hna, -⟩ | ⟨hna, -⟩ | ⟨-, hon, hfix⟩ | ⟨-, hnon, v, hv, hrefl, hnot, hnear⟩
  · exact absurd ha hna
  · exact absurd ha hna
  · left
    exact ⟨hon, fun x hx hxo => by rw [htA x hx]; exact hfix x hx hxo⟩
  · right
    refine ⟨hnon, v, hv, hrefl, hnot, fun x hx hmin => ?_⟩
    rw [htA x hx]
    exact hnear x hx hmin

/-- Target cases 3-4 for `A` (Flocchini2017Uniform, pp. 25-26, Lemma 5.3.11), in the stub form
with the unlocked hypothesis `hu`. Follows from `many_link_symmetric_middle_target_cases_lf`;
`hu` is not used. -/
theorem many_link_symmetric_middle_target_cases {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A)
    {g τ' : P → P} {φ : ℝ}
    (hgo : IsOrderIso A (primeSet (manyLinkMiddle A)) g)
    (hgf : ∀ x ∈ A \ stdWalker A, g x = x)
    (hτ' : IsOrderIso (primeSet (manyLinkMiddle A))
      ((Finset.range (manyLinkMiddle A).card).image
        (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ
          (manyLinkMiddle A).card)) τ')
    (hcomp : ∀ x ∈ A, τ' (g x) = target A x) :
    let c := center (manyLinkMiddle A)
    let Tg := (Finset.range (manyLinkMiddle A).card).image
      (polyVertex c (radius (manyLinkMiddle A)) φ (manyLinkMiddle A).card)
    ((∃ x ∈ A, OnSomeAxis A x) ∧ ∀ x ∈ A, OnSomeAxis A x → target A x = x) ∨
    ((¬ ∃ x ∈ A, OnSomeAxis A x) ∧ ∃ v, IsAxis A v ∧
      Tg.image (reflect c v) = Tg ∧ (∀ t ∈ Tg, ¬ OnLine c v t) ∧
      ∀ x ∈ A, (∀ y ∈ A, lineDist c v x ≤ lineDist c v y) →
        target A x ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) ∧
        ∀ t ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u),
          dist x (target A x) ≤ dist x t) :=
  many_link_symmetric_middle_target_cases_lf hn h hm hg hp ha hgo hgf hτ' hcomp

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
