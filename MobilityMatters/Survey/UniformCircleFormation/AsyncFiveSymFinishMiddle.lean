module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Five robots, Bi finish guard: the walkers-on-SEC/3 set M

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_sym_finish_middle` | PROVED |

Proof (as in `five_link_sym_transport`): `A` lies on `SEC`, so it is Waiting; its walkers are
non-empty, so `A` has more than one analogy class (`fiveWalker_none`) and the walkers form a movable
class (`fiveWalker_movable`). The radial move to `SEC/3` (`movable_class_radial_geometry`) is
injective, keeps the centre, gives a set that is neither Co-radial nor Half-disk, and its internal
points are the moved walkers, which keep their angle sequences (`walkers_radial_mu`) and so are
analogous: `M` is Waiting, hence Valid. The radius is read at an external point. The axis and
guard hypotheses are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem five_sym_finish_middle {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
    M.card = 5 ∧ IsValid M ∧ center M = center A ∧ radius M = radius A := by
  have _u1 := hvA
  have _u2 := hvB
  have _u3 := hguard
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
  show ((A \ W) ∪ W.image (antiFoot A)).card = 5 ∧ IsValid ((A \ W) ∪ W.image (antiFoot A)) ∧
    center ((A \ W) ∪ W.image (antiFoot A)) = center A ∧
    radius ((A \ W) ∪ W.image (antiFoot A)) = radius A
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
  exact ⟨hcardM, hMv, hcen, hrM⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
