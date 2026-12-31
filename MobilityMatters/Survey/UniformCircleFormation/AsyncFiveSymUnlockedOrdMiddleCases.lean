module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRelocationOrder
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymmetryShift
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMiddleCase3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedShape
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuomcPick

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: target cases 3/4 of the middle set

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, target cases 3-4 pp. 25-26, Lemma 5.3.11 pp. 66-67, Thm 5.4.3 pp. 73-75 (subtask of #2128) | `fsuo_mt_cases` | PROVED |
| helper: an equiangular set has one analogy class | `fsuomc_equi_numClasses` | PROVED |

Proof. With five points only target case 3 occurs. `A` has the axis `v` and more than one
analogy class (it has walkers), so it is Bi-aperiodic (`five_asym_axis_type`; an equiangular set
has one class). Bi-aperiodicity gives an axis `u` with classes `{x, ρ_u x}` (`lcl_bi_axis`), and
the five-point shape on `u` (`fsl_axis_shape`) gives `a ∈ A` fixed by `ρ_u`, so `{a}` is a class
and `target A a = a` (`fsl_axis_targets`). Hence `a` is satisfied, so it is not a walker (the
walkers are the improvable class `walkersOnSEC A`, which has an unsatisfied point), so `g a = a`
and `τ' a = a`. As in `fsuo_middle_target`, the reflection frame of `u` fixes `M`, `E(M)` and the
principal relocation, so `u` is an axis of `T = primeSet M` with `center T = center A`, and `a`
lies on it. Two points of `T` on axes are concordant (`lss_axis_concordant`), so `τ'` fixes every
point of `T` on an axis (`msc3_fix_of_conc`): the first disjunct. The hypotheses `hvB`, `ht`,
`hfix`, `hguard`, `hb` are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- An equiangular set has a single analogy class. -/
theorem fsuomc_equi_numClasses {S : Finset P} (hS : S.Nonempty) (hE : IsEquiangular S) :
    numClasses S = 1 := by
  obtain ⟨L, hL⟩ := Finset.card_eq_one.1 hE
  have hα : ∀ x ∈ S, alphaSeq S x = L := by
    intro x hx
    have h1 : alphaSeq S x ∈ ({L} : Finset (List ℝ)) := hL ▸ Finset.mem_image_of_mem _ hx
    exact Finset.mem_singleton.1 h1
  unfold numClasses
  rw [Finset.card_eq_one]
  refine ⟨min L L.reverse, ?_⟩
  ext l
  rw [Finset.mem_singleton]
  constructor
  · intro hl
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
    simp only [mu, betaSeq, hα y hy]
  · rintro rfl
    obtain ⟨x0, hx0⟩ := hS
    refine Finset.mem_image.2 ⟨x0, hx0, ?_⟩
    simp only [mu, betaSeq, hα x0 hx0]

/-- If `pickClass A Q` is nonempty, it satisfies `Q` (an application of the shared `pickClass_prop_of_nonempty`). -/
private theorem fsuomc_pick {A : Finset P} {Q : Finset P → Prop}
    (h : (pickClass A Q).Nonempty) : Q (pickClass A Q) :=
  pickClass_prop_of_nonempty h

/-- Target cases 3/4 for a five-robot, unlocked configuration `A` with ordinary walkers (`fiveWalker A = walkersOnSEC A`) in an ASYNC valid chain link `A → B` with axis `v`. Given order isomorphisms `g` (fixing non-walkers) and `τ'` onto a regular polygon on the middle set `M`, with `τ' ∘ g = target A` on `A`, the prime set `T = primeSet M` has an axis and either some point of `T` lies on an axis and `τ'` fixes every point of `T` on an axis, or no point lies on an axis and `τ'` sends the points of `T` closest to an axis to nearest closest points of the polygon. The proof establishes the first disjunct; `hvB`, `ht`, `hfix`, `hguard`, `hb` are unused. -/
theorem fsuo_mt_cases {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hb : ¬ FiveBiWalkerCase (footSet A))
    (hW : fiveWalker A = walkersOnSEC A) {g τ' : P → P} {φ : ℝ}
    (hgo : IsOrderIso A (primeSet ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) g)
    (hgf : ∀ x ∈ A \ fiveWalker A, g x = x)
    (hτ' : IsOrderIso (primeSet ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))
      ((Finset.range ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)).card).image
        (polyVertex (center ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))
          (radius ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) φ
          ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)).card)) τ')
    (hcomp : ∀ x ∈ A, τ' (g x) = target A x) :
    let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
    let c := center M
    let T := primeSet M
    let Tg := (Finset.range M.card).image (polyVertex c (radius M) φ M.card)
    (HasAxis T ∧ (∃ x ∈ T, OnSomeAxis T x) ∧ ∀ x ∈ T, OnSomeAxis T x → τ' x = x) ∨
    (HasAxis T ∧ (¬ ∃ x ∈ T, OnSomeAxis T x) ∧ ∃ v, IsAxis T v ∧
      Tg.image (reflect c v) = Tg ∧ (∀ t ∈ Tg, ¬ OnLine c v t) ∧
      ∀ x ∈ T, (∀ y ∈ T, lineDist c v x ≤ lineDist c v y) →
        τ' x ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) ∧
        ∀ t ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u),
          dist x (τ' x) ≤ dist x t) := by
  intro M0 c0 T0 Tg0
  have _u1 := hvB
  have _u2 := ht
  have _u3 := hfix
  have _u4 := hguard
  have _u5 := hb
  obtain ⟨hA5, hAv, hsec, hWne, -⟩ := h
  have hr := ft_radius_pos hAv
  have hC := hAv.2.1
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAwait : IsWaiting A := by
    refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
    · have hd : dist x (center A) = radius A := hsec x hx
      unfold InInt3 at hlt
      linarith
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
  obtain ⟨himg, hinj, hray, hcen, hnCR, hnHD, hon, -, -, hintEq, hext, hrel⟩ :=
    movable_class_radial_geometry hAv hsec hM
  set W := fiveWalker A with hWdef
  set M := (A \ W) ∪ W.image (antiFoot A) with hMdef
  have hWsub : W ⊆ A := by
    obtain ⟨x, -, hx⟩ := hM.1
    rw [hx]
    exact Finset.filter_subset _ _
  have hpick : IsImprovable A (walkersOnSEC A) := by
    have hne : (walkersOnSEC A).Nonempty := by rw [← hW]; exact hWne
    have hnum : ¬ numClasses A ≤ 1 := by omega
    rw [walkersOnSEC] at hne ⊢
    simp only [hnum, hu, not_false_eq_true, ↓reduceIte] at hne ⊢
    exact fsuomc_pick hne
  obtain ⟨-, ⟨x0, hx0, hns⟩, -⟩ := hpick
  rw [← hW] at hx0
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
  have hcardM : M.card = 5 := by rw [← himg, Finset.card_image_of_injOn hinj, hA5]
  have hCclass : ∀ c ∈ W, ∀ c' ∈ W, mu A c = mu A c' := by
    obtain ⟨x, -, hCx⟩ := hM.1
    intro c hc c' hc'
    rw [hCx] at hc hc'
    unfold analogyClass at hc hc'
    rw [(Finset.mem_filter.1 hc).2, (Finset.mem_filter.1 hc').2]
  set rad : P → P := fun x => if x ∈ W then antiFoot A x else x with hrad
  have hmuT : ∀ x ∈ A, mu M (rad x) = mu A x :=
    walkers_radial_mu hcen hC hnCR (by omega) himg hinj hray
  have hgC : ∀ c ∈ W, mu M (antiFoot A c) = mu A c := by
    intro c hc
    have h := hmuT c (hWsub hc)
    simp only [hrad, hc, ite_true] at h
    exact h
  have hWait : IsWaiting M := by
    refine ⟨fun x hx hlt => ?_, fun x hx y hy => ?_⟩
    · unfold InInt3 at hlt
      have hd := dist_nonneg (x := x) (y := center M)
      rcases hon x hx with h | h
      · unfold OnSEC at h; linarith
      · unfold OnSEC3 at h; linarith
    · rw [hintEq] at hx hy
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c', hc'', rfl⟩ := Finset.mem_image.1 hy
      rw [hgC c hc', hgC c' hc'']
      exact hCclass c hc' c' hc''
  have hMv : IsValid M := ⟨by omega, hnCR, hnHD, Or.inr hWait⟩
  have hMr : IsReady M := by
    refine ⟨fun x hx => (hon x hx).imp id (fun h => ?_), W, hrel, ?_⟩
    · unfold OnSEC3 at h; unfold InSED3; exact h.le
    · rw [hext, Finset.sdiff_union_of_subset hWsub]; exact hM.1
  have hp := std_principalReloc_spec hMv
  have hprimeM : primeSet M = extPts M ∪ principalReloc M := by
    unfold primeSet; simp only [hMr, ite_true]
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hTon : ∀ t ∈ extPts M ∪ principalReloc M, OnSEC M t := by
    obtain ⟨f, hf, he⟩ := hp.1
    rw [he]
    exact fc_union_onSEC hf
  have hcr := ft_center_radius hMne Finset.subset_union_left hTon
  rw [← hprimeM] at hcr
  have hTv := std_relocation_valid hMv hp.1
  rw [← hprimeM] at hTv
  -- every axis of `A` is an axis of `primeSet M`
  have haxis : ∀ u, IsAxis A u → IsAxis (primeSet M) u := by
    intro u hu'
    obtain ⟨hv0, hAx⟩ := hu'
    have hs : dot u u ≠ 0 := by
      rw [← inner_eq_dot]
      exact inner_self_ne_zero.2 hv0
    let F := mlgFrame (center A) (mlgRef u u) (mlgRef_orth hs rfl)
    have hFe : F.toLocal = reflect (center A) u := funext (mlgRef_reflect hs)
    have hFA : A.image F.toLocal = A := by
      rw [hFe]
      exact hAx
    obtain ⟨w, hw, hWw⟩ := hM.1
    have hWF : W.image F.toLocal = W := by
      have hmu := mu_frame F hAne hC hw
      rw [hFA] at hmu
      have hclass := analogyClass_frame F hAne hC hw
      rw [hFA] at hclass
      have he : analogyClass A (F.toLocal w) = analogyClass A w := by
        unfold analogyClass
        rw [hmu]
      rw [hWw, ← hclass, he]
    have hanti : ∀ z, antiFoot A (F.toLocal z) = F.toLocal (antiFoot A z) := by
      intro z
      have he := antiFoot_frame F hAne z
      rwa [hFA] at he
    have hMF : M.image F.toLocal = M := by
      have hI : (W.image (antiFoot A)).image F.toLocal =
          (W.image F.toLocal).image (antiFoot A) := by
        rw [Finset.image_image, Finset.image_image]
        apply Finset.image_congr
        intro z _
        simp only [Function.comp, hanti]
      rw [hMdef, Finset.image_union, hI, hWF]
      congr 1
      rw [Finset.image_sdiff _ _ (frame_injective F), hFA, hWF]
    have hE : (extPts M).image F.toLocal = extPts M := by
      have he := extPts_frame F hMne
      rw [hMF] at he
      exact he.symm
    have hR : (principalReloc M).image F.toLocal = principalReloc M := by
      have he := std_principalReloc_frame F hMv
      rw [hMF] at he
      exact he.symm
    refine ⟨hv0, ?_⟩
    rw [hcr.1, hcen, ← hFe, hprimeM, Finset.image_union, hE, hR]
  -- `A` is Bi-aperiodic
  have hB : IsBiAperiodic A := by
    rcases (five_asym_axis_type hA5 hAv hsec).1 ⟨v, hvA⟩ with hE | hB
    · exact absurd (fsuomc_equi_numClasses hAne hE) (by omega)
    · exact hB
  obtain ⟨u, huA, hcl⟩ := lcl_bi_axis hAv hsec hB
  obtain ⟨a, b, c, β, θ, hAeq, ha, hb', hc', hc'', hb'', hβ, hβθ, hθ1, hθ2⟩ :=
    fsl_axis_shape hA5 hAv hsec huA
  have haA : a ∈ A := by rw [hAeq]; simp
  have hta : target A a = a :=
    (fsl_axis_targets hA5 hAv hsec huA hAeq ha hb' hc' hc'' hb'' hβ hβθ hθ1 hθ2).1
  have haW : a ∉ W := by
    intro haW
    obtain ⟨x, -, hWx⟩ := hM.1
    have hclx : analogyClass A x = analogyClass A a := by
      rw [hWx] at haW
      have hm := (Finset.mem_filter.1 haW).2
      unfold analogyClass
      rw [hm]
    have hWa : W = {a} := by
      rw [hWx, hclx, hcl a haA, ha]
      simp
    rw [hWa, Finset.mem_singleton] at hx0
    apply hns
    rw [hx0]
    unfold Satisfied
    rw [mlg_foot_self hr (hsec a haA), hta]
  have hga : g a = a := hgf a (Finset.mem_sdiff.2 ⟨haA, haW⟩)
  have haT : a ∈ primeSet M := by
    have := hgo.1.mapsTo haA
    rw [hga] at this
    exact this
  have hτa : τ' a = a := by
    have := hcomp a haA
    rwa [hga, hta] at this
  have huT := haxis u huA
  have haxa : OnSomeAxis (primeSet M) a :=
    ⟨u, huT, by rw [hcr.1, hcen]; exact fslt_on_line ha⟩
  have hm2 : 2 ≤ M.card := by omega
  have hrMpos : 0 < radius M := by rw [hrM]; exact hr
  left
  refine ⟨⟨u, huT⟩, ⟨a, haT, haxa⟩, fun x hx hax => ?_⟩
  exact msc3_fix_of_conc hm2 hrMpos hTv.2 hcr.1 hcr.2 hτ' haT hx hτa
    (lss_axis_concordant hTv.1 hTv.2 haT hx haxa hax)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
