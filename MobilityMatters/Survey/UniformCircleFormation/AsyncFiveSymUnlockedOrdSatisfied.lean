module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsuoIsoUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymTransport

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: the landing points are satisfied in B

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 (subtask of #1657) | `fsuo_satisfied` | PROVED |

Proof (as the end of `many_link_symmetric_gain_of_noMerge`, Lemma 5.3.11 pp. 66–67). The prefix
of `five_link_sym_transport` gives the order isomorphism `g : A → B` fixing the non-walkers and
sending a walker `w` to `fiveFinish M (antiFoot A w)`, which is `target A w` by `hL`; `B` is Valid,
on `SEC`, with `SED(B) = SED(A)`. Both `A` and `B` have the axis `v`, so `target A` and `target B`
are the mean-angle target maps (`target_eq_of_isTargetMap_axis`, `symMeanTarget_isTargetMap`),
order isomorphisms onto their images (`symMeanTarget_order`), and these images agree (`ht`). So
`target B ∘ g` and `target A` are order isomorphisms of `A` onto the same polygon agreeing at a
non-walker (`hfix`), hence equal (`fsuo_iso_unique`). For a walker, `target B (target A w) =
target A w`, and `target A w` lies on `SEC(B)`, so it is its own footprint. The hypotheses `hu`,
`hguard`, `hb`, `hW` are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Copy of `msg_iso_unique` (AsyncManyLinkSymGain.lean). -/
theorem fsuo_iso_unique {S T : Finset P} (hC : ¬ IsCoRadial S) {f g : P → P}
    (hf : IsOrderIso S T f) (hg : IsOrderIso S T g) {e : P} (he : e ∈ S) (hfe : f e = g e) :
    ∀ x ∈ S, f x = g x := by
  exact ucf_iso_unique hC hf hg he hfe

/-- An order isomorphism onto `T` has image `T`. -/
theorem fsuo_iso_image {S T : Finset P} {f : P → P} (hf : IsOrderIso S T f) : S.image f = T := by
  apply Finset.coe_injective
  rw [Finset.coe_image]
  exact hf.1.image_eq

/-- The target map of a Valid set on `SEC` with an axis is an order isomorphism onto its image. -/
theorem fsuo_target_iso {S : Finset P} (hS : IsValid S) (hsec : ∀ z ∈ S, OnSEC S z)
    {v : P} (hv : IsAxis S v) : IsOrderIso S (S.image (target S)) (target S) := by
  have hne : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  obtain ⟨x, hx⟩ := hne
  have hord := symMeanTarget_order hS hsec hx
  have hch : ∀ z ∈ S, target S z = symMeanTarget S z := by
    apply target_eq_of_isTargetMap_axis hS
    · rw [primeSet_eq_of_onSEC hS hsec]; exact ⟨v, hv⟩
    · exact symMeanTarget_isTargetMap hS hsec ⟨v, hv⟩
  have himg : S.image (target S) = S.image (symMeanTarget S) := Finset.image_congr hch
  rw [himg, fsuo_iso_image hord]
  exact mlg_iso_congr hord (fun z hz => (hch z hz).symm)

/-- Five robots, ASYNC: along a `ValidChainLink fiveWalker fiveFinish 5 A B`, the targets of the walkers of `A` are satisfied in `B`: `∀ w ∈ fiveWalker A, Satisfied B (target A w)`. `hfix` says non-walkers keep their targets (`target A x = target B x`), `hL` identifies `fiveFinish M (antiFoot A w)` with `target A w` for walkers, `hvA` and `hvB` give the common axis `v`, and `ht` says the target images of `A` and `B` agree. The hypotheses `hu`, `hguard`, `hb`, `hW` are accepted but unused. The proof forms the order isomorphism `g` fixing non-walkers and sending a walker `w` to `target A w`, shows `target B ∘ g` and `target A` agree at a non-walker and hence everywhere by `fsuo_iso_unique`, so each walker target lies on `SEC(B)` and is its own footprint in `B`. -/
theorem fsuo_satisfied {A B : Finset P}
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
    (hL : ∀ w ∈ fiveWalker A, fiveFinish ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) (antiFoot A w) = target A w) :
    ∀ w ∈ fiveWalker A, Satisfied B (target A w) := by
  have _u1 := hu
  have _u2 := hguard
  have _u3 := hb
  have _u4 := hW
  obtain ⟨hA5, hAv, hsec, hWne, hB0⟩ := h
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
  have hgfix : ∀ z ∈ A \ W, g z = z := by
    intro z hz
    simp only [hgdef, ite_eq_right (Finset.mem_sdiff.1 hz).2]
  -- the two target maps are order isomorphisms onto the same polygon
  have hisoA := fsuo_target_iso hAv hsec hvA
  have hisoB := fsuo_target_iso hBv hBon hvB
  rw [← ht] at hisoB
  have hcomp := mlg_iso_comp hord hisoB
  obtain ⟨e, he⟩ := hEne
  have hagree := fsuo_iso_unique hC hcomp hisoA (Finset.sdiff_subset he)
    (by show target B (g e) = target A e; rw [hgfix e he]; exact (hfix e he).symm)
  -- a landing point
  intro w hw
  have hgw : g w = target A w := by
    simp only [hgdef, ite_eq_left hw]
    exact hL w hw
  have hlB : target A w ∈ B := by
    have h' := hord.1.mapsTo (hWsub hw)
    rw [Finset.mem_coe, hgw] at h'
    exact h'
  unfold Satisfied
  rw [mlg_foot_self (ft_radius_pos hBv) (hBon _ hlB)]
  have h1 := hagree w (hWsub hw)
  simp only [hgw] at h1
  exact h1.symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
