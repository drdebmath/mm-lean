module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: the Uni-aperiodic branch of finishSet5 does not fire on the ordinary-walker middle set

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 (subtask of #2131, #1657) | `fsuo_fs_notUni` | PROVED |
| helper: an axis of a non-co-radial set gives `alphaMin = betaMin` | `fsuon_axis_min` | PROVED |

Proof (as in `fsuo_middle_target`). The walkers form a movable class of `A`
(`fiveWalker_movable`); the radial move (`movable_class_radial_geometry`) makes
`M = (A \ W) ∪ W.image (antiFoot A)` Valid with `center M = center A`. The reflection frame of the
axis `v` of `A` fixes `A`, the class `W`, hence `M`, `E(M)` and the principal relocation of `M`
(`std_principalReloc_frame`), so `v` is an axis of `T = E(M) ∪ P`. All points of `T` lie on
`SEC(M)`, so `T` is not co-radial, and the axis reverses the angle sequences: `alphaMin T =
betaMin T` (as `fac_axis_min`), so `T` is not Uni-aperiodic. The hypotheses `hvB`, `ht`, `hfix`,
`hguard`, `hb` and `htent` are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- `fac_axis_min` assuming only that the set is not co-radial. -/
theorem fsuon_axis_min {A : Finset P} (hC : ¬ IsCoRadial A) (hne : A.Nonempty)
    (hax : HasAxis A) : alphaMin A = betaMin A := by
  obtain ⟨v, hv, hvS⟩ := hax
  have hvv : dot v v ≠ 0 := by
    intro h0
    apply hv
    unfold dot at h0
    exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
      (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
  obtain ⟨F, hF⟩ : ∃ F : Frame, F = mlgFrame (center A) (mlgRef v v) (mlgRef_orth hvv rfl) :=
    ⟨_, rfl⟩
  have hFv : ∀ z, F.toLocal z = reflect (center A) v z := by
    intro z
    rw [hF]
    exact mlgRef_reflect hvv z
  have hFS : A.image F.toLocal = A := by
    conv_rhs => rw [← hvS]
    exact Finset.image_congr (fun z _ => hFv z)
  have hdet : ¬ 0 < F.R.det := by rw [hF]; exact mlgRef_det hvv rfl
  obtain ⟨x0, hx0⟩ := hne
  have hRx : reflect (center A) v x0 ∈ A := by
    rw [← hFv, ← hFS]
    exact Finset.mem_image_of_mem _ hx0
  have hal : alphaSeq A (reflect (center A) v x0) = betaSeq A x0 := by
    have := alphaSeq_frame F ⟨x0, hx0⟩ hC hx0
    rwa [ite_eq_right hdet, hFS, hFv] at this
  exact lcl_min_eq ⟨x0, hx0⟩ (lcl_img_eq hC hx0 hRx hal)

-- The fixed contract carries hypotheses that this proof does not need.
set_option linter.unusedVariables false in
/-- Five robots in ASYNC, ordinary unlocked walkers (Flocchini2017Uniform, Thm 5.4.3, pp. 73–75): for a valid chain link `A → B` from `fiveWalker` to `fiveFinish` with `|A| = 5` and `A` not locked, the Uni-aperiodic branch of `finishSet5` does not fire on the middle set. Here `M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)` is the set after the walkers' radial move and `T = extPts M ∪ principalReloc M`. The conclusion says that `T` is not Uni-aperiodic, or `principalReloc M` does not have exactly one point, or no `q` makes `FiveUniCand M T (principalReloc M) q` hold. The proof only uses the axis `v` of `A` (`hvA`). The walkers form a movable class, so `M` is valid with the same centre. The reflection in `v` fixes `A`, the walker class, `M`, `extPts M` and `principalReloc M`, so `v` is an axis of `T`. All points of `T` lie on `SEC(M)`, so `T` is not co-radial, and `fsuon_axis_min` gives `alphaMin T = betaMin T`, contradicting Uni-aperiodicity. The remaining hypotheses (`hvB`, `ht`, `hfix`, `hguard`, `hb`, `hW`, `htent`) belong to the fixed contract and are not used. -/
theorem fsuo_fs_notUni {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hb : ¬ FiveBiWalkerCase (footSet A))
    (hW : fiveWalker A = walkersOnSEC A)
    (htent : tentativeFinish ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = (fiveWalker A).image (target A)) :
    ¬ (IsUniAperiodic (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
          principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) ∧
        (principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))).card = 1 ∧
        ∃ q, FiveUniCand ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))
          (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
            principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))
          (principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) q) := by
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
  obtain ⟨himg, hinj, hray, hcen, hnCR, hnHD, hon, -, -, hintEq, hext, -⟩ :=
    movable_class_radial_geometry hAv hsec hM
  set W := fiveWalker A with hWdef
  set M := (A \ W) ∪ W.image (antiFoot A) with hMdef
  set rad : P → P := fun x => if x ∈ W then antiFoot A x else x with hrad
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
  have hp := std_principalReloc_spec hMv
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hTon : ∀ t ∈ extPts M ∪ principalReloc M, OnSEC M t := by
    obtain ⟨f, hf, he⟩ := hp.1
    rw [he]
    exact fc_union_onSEC hf
  have hTc : center (extPts M ∪ principalReloc M) = center M :=
    (ft_center_radius hMne Finset.subset_union_left hTon).1
  -- the axis `v` of `A` is an axis of `T = E(M) ∪ P`
  have haxis : HasAxis (extPts M ∪ principalReloc M) := by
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
    have hE : (extPts M).image F.toLocal = extPts M := by
      have he := extPts_frame F hMne
      rw [hMF] at he
      exact he.symm
    have hR : (principalReloc M).image F.toLocal = principalReloc M := by
      have he := std_principalReloc_frame F hMv
      rw [hMF] at he
      exact he.symm
    refine ⟨v, hv0, ?_⟩
    rw [hTc, hcen, ← hFe, Finset.image_union, hE, hR]
  have hTnCR : ¬ IsCoRadial (extPts M ∪ principalReloc M) :=
    not_isCoRadial_of_onSEC (by rw [hrM]; exact hr) hTon
  have hTne : (extPts M ∪ principalReloc M).Nonempty := by
    obtain ⟨e, he⟩ := hEne
    exact ⟨e, Finset.mem_union_left _ (by rw [hext]; exact he)⟩
  rintro ⟨⟨-, hU⟩, -, -⟩
  exact hU (fsuon_axis_min hTnCR hTne haxis)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
