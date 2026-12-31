module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishCorr
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymTransport
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FstSumReflect

@[expose] public section

/-!
# Five robots in ASYNC: Axis and target transport

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3, pp. 73–75 (symmetric case), with
the target definition and the walkers/finish procedures of §4.1–4.2 (pp. 18–37). The argument is
the one of Lemma 5.3.11 (pp. 66–67), redone for the five-robot rules `fiveWalker`, `fiveFinish`;
the statements of Lemmas 5.3.11–5.3.13 for `n > 5` are not used.

Proof. Let `A` be a link of the chain, `W = fiveWalker A`. `A` lies on `SEC`, so it is Waiting;
`W` is non-empty, so `A` has more than one analogy class (`fiveWalker_none`) and `W` is a movable
class (`fiveWalker_movable`). Moving `W` radially to `SEC/3` gives the Valid and Ready set `M`
(`movable_class_radial_geometry`, `walkers_radial_mu`), with the same centre and radius; its
internal points are the moved walkers. `fiveFinish_corr` (Prop. 4.1.20, including the exceptional
`n = 5` finish sets and walkers that are already satisfied) sends them in order onto `SEC`, so
`B = E(M) ∪ Fs(I(M))` is Valid, on `SEC`, with the same `SED`, and the map `g` (each walker to its
finish point, the other points fixed) is an order isomorphism `A → B`.
* **Axis.** The reflection in the axis is a frame fixing `A`; it fixes the analogy class `W`, hence
  `M`, `E(M)`, `I(M)`, and by `finishEquivariant_fiveFinish` the finish points, hence `B`.
* **Targets.** `A` and `B` are on `SEC` with an axis, so their targets are the mean-angle polygons
  (`symMeanTarget_isTargetMap`, uniqueness `target_eq_of_isTargetMap_axis`). For a non-walker `x`
  and its mirror image `y` (also a non-walker), the clockwise angle sums at `x` in `A` and `B`
  agree (the reflection pairs the angles; the count of points past `y` is preserved by `g`,
  `mlg_count_eq`). So the two polygons coincide, `g` carries the targets of `A` to those of `B`,
  and the non-walkers keep their targets.

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 (axis and targets kept by a link) | `five_link_sym_transport` | PROVED |
| helper: angle sum at a mirrored point | `fst_sum_reflect` | PROVED (thin application of `ucf_cw_sum_reflect`, `Shared/FstSumReflect`) |
| helper: `S' = S` on `SEC` | `primeSet_eq_of_onSEC` | PROVED (in `Shared/Helpers02`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The clockwise angle sum at a mirrored point. If an injective map `f` permutes `S` and reverses
the clockwise angles, `cw c x (f z) = cw c z y` for `z ∈ S`, then twice the sum of the clockwise
angles from `x` to the points of `S` is `|S| · cw c x y` plus `2π` times the number of points `z`
of `S` with `cw c x y < cw c x z`. In `five_link_sym_transport` it is applied, with `f` the
reflection in the axis, to `A` and to `B`: their angle sums at the non-walker `x` then agree once
their cardinalities and these counts agree. Thin application of the shared
`ucf_cw_sum_reflect` (`Shared/FstSumReflect.lean`). -/
theorem fst_sum_reflect (S : Finset P) (c x y : P) (f : P → P)
    (hf : Function.Injective f) (hfS : S.image f = S)
    (hrev : ∀ z ∈ S, cw c x (f z) = cw c z y) :
    2 * (∑ z ∈ S, cw c x z) =
      (S.card : ℝ) * cw c x y +
        ((S.filter fun z => cw c x y < cw c x z).card : ℝ) * (2 * Real.pi) :=
  ucf_cw_sum_reflect S c x y f hf hfS hrev

/-- Theorem 5.4.3, symmetric case (pp. 74–75): for a link `A → B` of the five-robot chain
(`ValidChainLink fiveWalker fiveFinish 5 A B`) and an axis `v` of `A`, `v` is also an axis of `B`,
the target images agree, `A.image (target A) = B.image (target B)`, and every point of `A` that is
not a walker has the same target in `A` and in `B`. -/
theorem five_link_sym_transport {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P} (hv : IsAxis A v) :
    IsAxis B v ∧ A.image (target A) = B.image (target B) ∧
      ∀ x ∈ A \ fiveWalker A, target A x = target B x := by
  obtain ⟨hA5, hAv, hsec, hWne, hB0⟩ := h
  have hr := ft_radius_pos hAv
  have hC := hAv.2.1
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  -- `A` is Waiting with more than one class, and its walkers form a movable class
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
  have hWsub : W ⊆ A := by
    obtain ⟨x, -, hx⟩ := hM.1
    rw [hx]
    exact Finset.filter_subset _ _
  have hEne : (A \ W).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hM.2.1 (Finset.Subset.antisymm hWsub hsub)
  -- the intermediate set `M`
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
  have harg : ∀ x ∈ A, argAt (center A) (rad x) = argAt (center A) x := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hray x hx
    exact mlg_arg ht hxt
  have hradIso : IsOrderIso A M rad :=
    mlg_radial_iso rad hcen hC hnCR (by omega) himg hinj harg
  -- the finish relocation and the next set `B`
  set L := (intPts M).image (fiveFinish M) with hLdef
  have hB : B = extPts M ∪ L := hB0
  obtain ⟨⟨hIso, hSec⟩, hOn⟩ := fiveFinish_corr M hcardM hMv hMr
  have hEI : ∀ z, z ∈ intPts M → z ∉ extPts M := by
    intro z hz he; exact (fc_int_mem hz).2 (fc_ext_mem he).2
  have hinjI : Set.InjOn (fiveFinish M) (intPts M : Set P) := by
    intro a ha b hb hab
    apply hIso.1.injOn (fc_int_mem ha).1 (fc_int_mem hb).1
    simp only [ite_eq_right (hEI a ha), ite_eq_right (hEI b hb)]
    exact hab
  have hReloc : IsRelocation M L :=
    ⟨fiveFinish M, ⟨hinjI, fun x hx => ⟨hOn x hx, hSec x hx⟩⟩, rfl⟩
  obtain ⟨hBv, hBon⟩ := std_relocation_valid hMv hReloc
  rw [← hB] at hBv hBon
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hsubE : extPts M ⊆ B := by rw [hB]; exact Finset.subset_union_left
  have hBonM : ∀ t ∈ B, OnSEC M t := by
    intro t ht
    rw [hB] at ht
    rcases Finset.mem_union.1 ht with he | hl
    · exact (fc_ext_mem he).2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hl
      exact hOn z hz
  obtain ⟨hcB, hrB⟩ := ft_center_radius hMne hsubE hBonM
  rw [hcen] at hcB
  rw [hrM] at hrB
  set g : P → P := fun x => if x ∈ W then fiveFinish M (antiFoot A x) else x with hgdef
  have hIsoB : IsOrderIso M B (fun x => if x ∈ extPts M then x else fiveFinish M x) := by
    rw [hB]; exact hIso
  have hord : IsOrderIso A B g := by
    refine mlg_iso_congr (mlg_iso_comp hradIso hIsoB) ?_
    intro x hx
    by_cases hw : x ∈ W
    · have hi : antiFoot A x ∈ intPts M := by
        rw [hintEq]; exact Finset.mem_image_of_mem _ hw
      simp only [hgdef, hrad, ite_eq_left hw, ite_eq_right (hEI _ hi)]
    · have he : x ∈ extPts M := by
        rw [hext]; exact Finset.mem_sdiff.2 ⟨hx, hw⟩
      simp only [hgdef, hrad, ite_eq_right hw, ite_eq_left he]
  have hcardB : B.card = A.card :=
    (Finset.card_nbij g (fun a ha => hord.1.mapsTo ha) hord.1.injOn hord.1.surjOn).symm
  have hfix : ∀ z ∈ A \ W, g z = z := by
    intro z hz
    simp only [hgdef, ite_eq_right (Finset.mem_sdiff.1 hz).2]
  -- the reflection in the axis
  obtain ⟨vne, hvA⟩ := hv
  have hs : dot v v ≠ 0 := by rw [← inner_eq_dot]; exact inner_self_ne_zero.2 vne
  obtain ⟨F, hF, hFd, hFc⟩ : ∃ F : Frame, F.toLocal = reflect (center A) v ∧ ¬ 0 < F.R.det ∧
      F.toLocal (center A) = center A :=
    ⟨mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl), funext (mlgRef_reflect hs),
      mlgRef_det hs rfl, mlgFrame_center _ _ _⟩
  have hFA : A.image F.toLocal = A := by rw [hF]; exact hvA
  have hinjF := frame_injective F
  obtain ⟨w, hw, hWw⟩ := hM.1
  have hmuF : ∀ z ∈ A, mu A (F.toLocal z) = mu A z := by
    intro z hz; have := mu_frame F hAne hC hz; rwa [hFA] at this
  have hWF : W.image F.toLocal = W := by
    have h1 := analogyClass_frame F hAne hC hw
    rw [hFA] at h1
    have h2 : analogyClass A (F.toLocal w) = analogyClass A w := by
      unfold analogyClass; rw [hmuF w hw]
    rw [hWw, ← h1, h2]
  have hWmem : ∀ z, F.toLocal z ∈ W ↔ z ∈ W := by
    intro z
    conv_lhs => rw [← hWF]
    exact hinjF.mem_finset_image
  have hanti : ∀ z, antiFoot A (F.toLocal z) = F.toLocal (antiFoot A z) := by
    intro z; have := antiFoot_frame F hAne z; rwa [hFA] at this
  have hMF : M.image F.toLocal = M := by
    have hA2 : (W.image (antiFoot A)).image F.toLocal = (W.image F.toLocal).image (antiFoot A) := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro z _
      simp only [Function.comp, hanti]
    rw [hMdef, Finset.image_union, hA2, hWF]
    congr 1
    rw [Finset.image_sdiff _ _ hinjF, hFA, hWF]
  have hIF : (intPts M).image F.toLocal = intPts M := by
    have := intPts_frame F hMne; rw [hMF] at this; exact this.symm
  have hEF : (extPts M).image F.toLocal = extPts M := by
    have := extPts_frame F hMne; rw [hMF] at this; exact this.symm
  have hfin : ∀ z ∈ M, fiveFinish M (F.toLocal z) = F.toLocal (fiveFinish M z) := by
    intro z hz
    have := finishEquivariant_fiveFinish F M z hMv hMr hz
    rwa [hMF] at this
  have hLF : L.image F.toLocal = L := by
    rw [hLdef, Finset.image_image]
    conv_rhs => rw [← hIF]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro z hz
    exact (hfin z (Finset.filter_subset _ _ (Finset.mem_coe.1 hz))).symm
  have hBF : B.image F.toLocal = B := by rw [hB, Finset.image_union, hEF, hLF]
  have hBax : IsAxis B v := ⟨vne, by rw [hcB, ← hF]; exact hBF⟩
  -- the angle sums at a mirrored non-walker
  obtain ⟨x, hx⟩ := hEne
  set y := F.toLocal x with hydef
  have hAx : x ∈ A := Finset.sdiff_subset hx
  have hAy : y ∈ A := by rw [← hFA]; exact Finset.mem_image_of_mem _ hAx
  have hy : y ∈ A \ W := Finset.mem_sdiff.2 ⟨hAy, fun h => (Finset.mem_sdiff.1 hx).2
    ((hWmem x).1 h)⟩
  have hBx : x ∈ B := by
    have h := hord.1.mapsTo hAx
    rw [Finset.mem_coe, hfix x hx] at h
    exact h
  have hBy : y ∈ B := by
    have h := hord.1.mapsTo hAy
    rw [Finset.mem_coe, hfix y hy] at h
    exact h
  set c := center A with hcdef
  have hcounts := mlg_count_eq hord hC hBv.2.1 hcardB hAx hAy (hfix x hx) (hfix y hy)
  rw [hcB] at hcounts
  have hfilter :
      (B.filter fun z => cw c x y < cw c x z).card =
        (A.filter fun z => cw c x y < cw c x z).card := by
    have hA := Finset.card_filter_add_card_filter_not (s := A) (fun z => cw c x z ≤ cw c x y)
    have hB' := Finset.card_filter_add_card_filter_not (s := B) (fun z => cw c x z ≤ cw c x y)
    simp only [not_le] at hA hB'
    change (B.filter fun z => cw c x z ≤ cw c x y).card =
      (A.filter fun z => cw c x z ≤ cw c x y).card at hcounts
    omega
  have hFy : F.toLocal y = x := by
    rw [hydef, hF, ucf_reflect_reflect _ _ _ hs]
  have hsum (S : Finset P) (hS : IsValid S) (hSon : ∀ z ∈ S, OnSEC S z)
      (hcS : center S = c) (hFS : S.image F.toLocal = S) (hyS : y ∈ S) :
      2 * (∑ z ∈ S, cw c x z) =
        (S.card : ℝ) * cw c x y +
          ((S.filter fun z => cw c x y < cw c x z).card : ℝ) * (2 * Real.pi) := by
    have hne : ∀ z ∈ S, z ≠ c := by
      intro z hz e
      have h := hSon z hz
      unfold OnSEC at h
      rw [hcS, e, dist_self] at h
      exact (ft_radius_pos hS).ne' h.symm
    apply fst_sum_reflect S c x y F.toLocal hinjF hFS
    intro z hz
    have h := frame_cw F c y z (hne y hyS) (hne z hz)
    rw [hFc, hFy, ite_eq_right hFd] at h
    exact h
  have hsumEq : (∑ z ∈ B, cw (center B) x z) = ∑ z ∈ A, cw (center A) x z := by
    have hA := hsum A hAv hsec rfl hFA hAy
    have hB' := hsum B hBv hBon hcB hBF hBy
    rw [hcardB, hfilter] at hB'
    rw [hcB]
    linarith
  -- the mean-angle polygons coincide
  have hphase : symMeanPhase B x = symMeanPhase A x := by
    unfold symMeanPhase
    rw [hsumEq, hcB, hcardB]
  have hAord := symMeanTarget_order hAv hsec hAx
  have hBord := symMeanTarget_order hBv hBon hBx
  rw [hphase, hcB, hrB, hcardB] at hBord
  have hAnchor : symMeanTarget B x = symMeanTarget A x := by
    unfold symMeanTarget
    rw [hphase, hcB, hrB, hcardB]
  have hAgree : ∀ z ∈ A, symMeanTarget B (g z) = symMeanTarget A z := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := mlg_seq_surj hC hAx hz
    rw [mlg_seq_iso hord hAx, hfix x hx, mlg_seq_iso hBord hBx, mlg_seq_iso hAord hAx, hAnchor]
  have hchosen : ∀ z ∈ A, target A z = symMeanTarget A z := by
    apply target_eq_of_isTargetMap_axis hAv
    · rw [primeSet_eq_of_onSEC hAv hsec]
      exact ⟨v, vne, hvA⟩
    · exact symMeanTarget_isTargetMap hAv hsec ⟨v, vne, hvA⟩
  have hchosenB : ∀ z ∈ B, target B z = symMeanTarget B z := by
    apply target_eq_of_isTargetMap_axis hBv
    · rw [primeSet_eq_of_onSEC hBv hBon]
      exact ⟨v, hBax⟩
    · exact symMeanTarget_isTargetMap hBv hBon ⟨v, hBax⟩
  have hImage : A.image g = B := by
    ext t
    constructor
    · intro ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
      exact hord.1.mapsTo hz
    · intro ht
      obtain ⟨z, hz, he⟩ := hord.1.surjOn ht
      exact Finset.mem_image.2 ⟨z, hz, he⟩
  refine ⟨hBax, ?_, ?_⟩
  · have h1 : B.image (target B) = B.image (symMeanTarget B) :=
      Finset.image_congr (fun z hz => hchosenB z hz)
    have h2 : B.image (symMeanTarget B) = A.image (target A) := by
      calc
        B.image (symMeanTarget B) = (A.image g).image (symMeanTarget B) :=
          congrArg (fun S => S.image (symMeanTarget B)) hImage.symm
        _ = A.image (target A) := by
          rw [Finset.image_image]
          exact Finset.image_congr (fun z hz => (hAgree z hz).trans (hchosen z hz).symm)
    exact (h1.trans h2).symm
  · intro z hz
    have hzA : z ∈ A := Finset.sdiff_subset hz
    have hBz : z ∈ B := by
      have h' := hord.1.mapsTo hzA
      rw [Finset.mem_coe, hfix z hz] at h'
      exact h'
    have he := hAgree z hzA
    rw [hfix z hz] at he
    rw [hchosen z hzA, hchosenB z hBz, he]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
