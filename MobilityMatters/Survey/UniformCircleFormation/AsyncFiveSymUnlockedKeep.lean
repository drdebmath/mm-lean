module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishCorr
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Five robots in ASYNC: unlocked link keeps the non-walkers and their satisfaction

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 (non-walkers stay; retained satisfied points) | `five_link_sym_unlocked_keep` | PROVED |

Proof (the middle-set part follows `five_link_sym_transport`): `A` is Waiting with non-empty
walkers, so the walkers form a movable class; the radial move gives the Valid and Ready set `M`
with `SED(M) = SED(A)` and `extPts M = A \ W`. `fiveFinish_corr` puts the finish points on
`SEC(M)`, so `B = extPts M ∪ Fs(I(M))` has `SED(B) = SED(A)` (`ft_center_radius`). A non-walker
`x` is in `extPts M ⊆ B`, lies on `SEC(B)`, so `foot B x = x = foot A x`, and
`target B x = target A x` (`hfix`). The hypotheses `hvA`, `hvB`, `ht`, `hu`, `hguard` are not
needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Five robots, ASYNC: along a `ValidChainLink fiveWalker fiveFinish 5 A B` (with `A` Waiting and a non-empty walker set), every non-walker `x ∈ A \ fiveWalker A` stays in `B`, and if `x` is satisfied in `A` it is satisfied in `B`. The hypothesis `hfix` says that non-walkers keep their targets (`target A x = target B x`). The hypotheses `hvA`, `hvB`, `ht`, `hu`, `hguard` are accepted but unused. The proof moves the walkers radially to the Valid and Ready set `M`, uses `fiveFinish_corr` to place the finish points on `SEC(M)`, and shows `B` has the same smallest enclosing disk as `A`, so non-walkers lie on `SEC(B)` and their feet and targets agree. -/
theorem five_link_sym_unlocked_keep {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    ∀ x ∈ A \ fiveWalker A, x ∈ B ∧ (Satisfied A x → Satisfied B x) := by
  have _u1 := hvA
  have _u2 := hvB
  have _u3 := ht
  have _u4 := hu
  have _u5 := hguard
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
  set L := (intPts M).image (fiveFinish M) with hLdef
  have hB : B = extPts M ∪ L := hB0
  obtain ⟨-, hOn⟩ := fiveFinish_corr M hcardM hMv hMr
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
  -- the non-walkers
  intro x hx
  have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
  refine ⟨hsubE (by rw [hext]; exact hx), fun hs => ?_⟩
  have hxB : OnSEC B x := by
    unfold OnSEC
    rw [hcB, hrB]
    exact hsec x hxA
  have hrBpos : 0 < radius B := by rw [hrB]; exact hr
  unfold Satisfied at hs ⊢
  rw [mlg_foot_self hrBpos hxB, ← hfix x hx, ← hs, mlg_foot_self hr (hsec x hxA)]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
