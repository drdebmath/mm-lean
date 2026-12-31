module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRelocationOrder
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdMiddleCases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuomcPick
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuomtIsoComp

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: the middle set keeps the walker targets

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75, Lemma 5.3.11 pp. 66–67 (subtask of #1657) | `fsuo_middle_target` | PROVED (target cases 3/4 from subtask #2250 `fsuo_mt_cases`) |

Proof (as `many_link_symmetric_middle_targetMap`, n > 5). `A` is on `SEC`, hence Waiting, with
non-empty walkers, so they form a movable class (`fiveWalker_movable`); the radial move
(`movable_class_radial_geometry`) gives `intPts M = W.image (antiFoot A)`, `extPts M = A \ W`,
`SED(M) = SED(A)`, and `M` is Valid and Ready (as in `five_link_sym_unlocked_keep`). The walkers are
`walkersOnSEC A = pickClass A (IsImprovable A)` (`hW`, `hu`), so some walker is unsatisfied and `A`
has a target map `τA`. `fro_finish_corr` gives `σ : M → primeSet M` fixing `E(M)`; the radial map is an
order isomorphism `A → M` (`mlg_radial_iso`); `τ' = τA ∘ (σ ∘ rad)⁻¹` maps `primeSet M` onto the
regular pentagon; #2250 gives target case 3 or 4, so `τ'∘σ` is a target map of `M` sending each
`antiFoot A w` to `target A w`. The reflection frame of the axis `v` of `A` fixes `M`, `E(M)` and the
principal relocation, so `primeSet M` has an axis and its target map is unique
(`target_eq_of_isTargetMap_axis`). The hypotheses `hvB`, `ht`, `hfix`, `hguard`, `hb` are used only
by #2250.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `pickClass A Q` is nonempty, the picked class satisfies `Q` (an application of the shared `pickClass_prop_of_nonempty`). -/
private theorem fsuomt_pick {A : Finset P} {Q : Finset P → Prop}
    (h : (pickClass A Q).Nonempty) : Q (pickClass A Q) :=
  pickClass_prop_of_nonempty h

/-- Composition of order isomorphisms: if `f` is an order isomorphism `A → M` and `σ` one `M → T`, then `x ↦ σ (f x)` is an order isomorphism `A → T`. -/
private theorem fsuomt_iso_comp {A M T : Finset P} {f σ : P → P} (hf : IsOrderIso A M f)
    (hσ : IsOrderIso M T σ) : IsOrderIso A T (fun x => σ (f x)) :=
  orderIso_comp hf hσ

/-- The inverse of an order isomorphism `g : A → T`, given by `Function.invFunOn g A`, is an order isomorphism `T → A`. -/
private theorem fsuomt_iso_inv {A T : Finset P} {g : P → P} (hg : IsOrderIso A T g) :
    IsOrderIso T A (Function.invFunOn g (A : Set P)) :=
  orderIso_inv hg

/-- Middle-set target theorem (Flocchini2017Uniform, Thm 5.4.3): for a valid chain link `A → B` with common axis `v`, unlocked `A`, equal target images and the guard/walker hypotheses, the middle set `M = (A \ walkers) ∪ walkers.image antiFoot` has `intPts M` equal to the moved walkers, and each moved walker `antiFoot A w` has the same target in `M` as `w` has in `A`. -/
theorem fsuo_middle_target {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hb : ¬ FiveBiWalkerCase (footSet A))
    (hW : fiveWalker A = walkersOnSEC A) :
    intPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = (fiveWalker A).image (antiFoot A) ∧
      ∀ w ∈ fiveWalker A, target ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) (antiFoot A w) = target A w := by
  have hcases := @fsuo_mt_cases A B h v hvA hvB ht hfix hu hguard hb hW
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
  set rad : P → P := fun x => if x ∈ W then antiFoot A x else x with hrad
  refine ⟨hintEq, ?_⟩
  have hWsub : W ⊆ A := by
    obtain ⟨x, -, hx⟩ := hM.1
    rw [hx]
    exact Finset.filter_subset _ _
  have hpick : IsImprovable A (walkersOnSEC A) := by
    have hne : (walkersOnSEC A).Nonempty := by rw [← hW]; exact hWne
    have hnum : ¬ numClasses A ≤ 1 := by omega
    rw [walkersOnSEC, ite_eq_right_of_eq_false _ _ (eq_false hnum),
      ite_eq_left_of_eq_true _ _ (eq_true hu)] at hne ⊢
    exact fsuomt_pick hne
  obtain ⟨-, ⟨x0, hx0, hns⟩, -⟩ := hpick
  have htarget : ∃ τ, IsTargetMap A τ := by
    by_contra hnone
    apply hns
    have hx0A : x0 ∈ A := hWsub (by rw [hW]; exact hx0)
    exact (mlg_foot_self hr (hsec x0 hx0A)).trans
      (show target A x0 = x0 from dite_eq_right hnone).symm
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
  -- the order isomorphism `M → primeSet M` fixing `E(M)`
  have hprimeM : primeSet M = extPts M ∪ principalReloc M := by
    unfold primeSet; simp only [hMr, ite_true]
  have hsigma : ∃ σ, IsOrderIso M (primeSet M) σ ∧ ∀ x ∈ extPts M, σ x = x := by
    obtain ⟨g, hg, -⟩ := fro_finish_corr hMv hp.1
    refine ⟨fun x => if x ∈ extPts M then x else g x, hprimeM ▸ hg, ?_⟩
    intro x hx
    simp only [hx, ite_true]
  -- the axis `v` of `A` is an axis of `primeSet M`
  have haxis : HasAxis (primeSet M) := by
    obtain ⟨hv0, hAx⟩ := hvA
    have hs : dot v v ≠ 0 := by
      rw [← inner_eq_dot]
      exact inner_self_ne_zero.2 hv0
    let F := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)
    have hFe : F.toLocal = reflect (center A) v := funext (mlgRef_reflect hs)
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
    have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
    have hE : (extPts M).image F.toLocal = extPts M := by
      have he := extPts_frame F hMne
      rw [hMF] at he
      exact he.symm
    have hR : (principalReloc M).image F.toLocal = principalReloc M := by
      have he := std_principalReloc_frame F hMv
      rw [hMF] at he
      exact he.symm
    have hTon : ∀ t ∈ extPts M ∪ principalReloc M, OnSEC M t := by
      obtain ⟨f, hf, he⟩ := hp.1
      rw [he]
      exact fc_union_onSEC hf
    have hTc : center (extPts M ∪ principalReloc M) = center M :=
      (ft_center_radius hMne Finset.subset_union_left hTon).1
    rw [hprimeM]
    refine ⟨v, hv0, ?_⟩
    rw [hTc, hcen, ← hFe, Finset.image_union, hE, hR]
  -- the radial map is an order isomorphism `A → M`
  have hrad_iso : IsOrderIso A M rad := by
    refine mlg_radial_iso rad hcen hC hnCR (by omega) himg hinj (fun x hx => ?_)
    obtain ⟨t, htp, hteq⟩ := hray x hx
    exact mlg_arg htp hteq
  -- the target map of `A`
  have htA_def : target A = Classical.choose htarget := by
    funext x
    exact dite_eq_left htarget
  obtain ⟨σA, φ, τA, -, hσAE, hτA, hcompA, -⟩ := Classical.choose_spec htarget
  have hextA : extPts A = A := Finset.filter_true_of_mem hsec
  have hprime : primeSet A = A := primeSet_eq_of_onSEC hAv hsec
  have hτA' : IsOrderIso A ((Finset.range M.card).image
      (polyVertex (center M) (radius M) φ M.card)) τA := by
    rw [hcen, hrM, hcardM, ← hA5]
    have := hτA
    rw [hprime] at this
    exact this
  have htA : ∀ x ∈ A, target A x = τA x := by
    intro x hx
    rw [htA_def, hcompA x hx, hσAE x (by rw [hextA]; exact hx)]
  obtain ⟨σ, hσ, hσE⟩ := hsigma
  have hgo := fsuomt_iso_comp hrad_iso hσ
  have hgf : ∀ x ∈ A \ W, σ (rad x) = x := by
    intro x hx
    have hxW := (Finset.mem_sdiff.1 hx).2
    have hm' : rad x = x := by simp only [hrad, hxW, ite_false]
    rw [hm']
    exact hσE x (by rw [hext]; exact hx)
  have hinv := fsuomt_iso_inv hgo
  have hτ' := fsuomt_iso_comp hinv hτA'
  have hleft : ∀ x ∈ A, Function.invFunOn (fun x => σ (rad x)) (A : Set P)
      (σ (rad x)) = x := fun x hx => hgo.1.invOn_invFunOn.1 hx
  have hcomp : ∀ x ∈ A, τA (Function.invFunOn (fun x => σ (rad x)) (A : Set P)
      (σ (rad x))) = target A x := by
    intro x hx
    rw [hleft x hx, htA x hx]
  have hc := hcases hgo hgf hτ' hcomp
  have hτ : IsTargetMap M
      (fun x => τA (Function.invFunOn (fun x => σ (rad x)) (A : Set P) (σ x))) :=
    ⟨σ, φ, fun t => τA (Function.invFunOn (fun x => σ (rad x)) (A : Set P) t),
      hσ, hσE, hτ', fun x _ => rfl, Or.inr (Or.inr hc)⟩
  intro w hw
  have hmem : antiFoot A w ∈ M := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  rw [target_eq_of_isTargetMap_axis hMv haxis hτ _ hmem]
  have hmw : rad w = antiFoot A w := by simp only [hrad, hw, ite_true]
  have := hcomp w (hWsub hw)
  rw [hmw] at this
  exact this

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
