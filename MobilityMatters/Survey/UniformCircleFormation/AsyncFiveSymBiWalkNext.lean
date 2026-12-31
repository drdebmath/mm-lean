module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerAngleTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishImage
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkShape
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNextPrincipal
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNextTentFirst
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNextIntTarget
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNextOverride

@[expose] public section

/-!
# Five robots in ASYNC, Bi walker exception: Bi walker exception: the walkers land on their far targets

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `five_bi_walk_next` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem five_bi_walk_next {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hcase : FiveBiWalkerCase A) :
    center B = center A ∧ radius B = radius A ∧
      B = (A \ fiveWalker A) ∪ (fiveWalker A).image (target A) := by
  obtain ⟨hA5, hAv, hsec, hWne, hnext⟩ := h
  let W := fiveWalker A
  let M := (A \ W) ∪ W.image (antiFoot A)
  have hAwait : IsWaiting A := ft_waiting (ft_radius_pos hAv) hsec ⟨rfl, rfl⟩
  have hclasses : 1 < numClasses A := by
    have hpos : 0 < numClasses A := by
      change 0 < (A.image (mu A)).card
      exact Finset.card_pos.2 ((ft_valid_nonempty hAv).image _)
    by_contra hnot
    rw [fiveWalker_none A hA5 hAv hAwait (by omega)] at hWne
    exact Finset.not_nonempty_empty hWne
  have hmove : IsMovable A W := fiveWalker_movable A hA5 hAv hAwait hsec hclasses
  obtain ⟨himage, hinj, hray, hcenter, hco, hhalf, hcircle, -, -, hint, hext, -⟩ :=
    movable_class_radial_geometry hAv hsec hmove
  change A.image (fun x => if x ∈ W then antiFoot A x else x) = M at himage
  change intPts M = W.image (antiFoot A) at hint
  change extPts M = A \ W at hext
  have hcardM : M.card = A.card := by
    rw [← himage, Finset.card_image_of_injOn hinj]
  have hWsub : W ⊆ A := by
    obtain ⟨x, -, hx⟩ := hmove.1
    rw [hx]
    exact Finset.filter_subset _ _
  have hsame : ∀ x ∈ W, ∀ y ∈ W, mu A x = mu A y := by
    obtain ⟨p, -, hp⟩ := hmove.1
    intro x hx y hy
    rw [hp] at hx hy
    unfold analogyClass at hx hy
    rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
  have hmu : ∀ x ∈ A, mu M (if x ∈ W then antiFoot A x else x) = mu A x :=
    walkers_radial_mu hcenter hAv.2.1 hco (by omega) himage hinj hray
  have hmuAnti : ∀ x ∈ W, mu M (antiFoot A x) = mu A x := by
    intro x hx
    simpa only [if_pos hx] using hmu x (hWsub hx)
  have hWait : IsWaiting M := by
    refine ⟨?_, ?_⟩
    · intro x hx hlt
      change dist x (center M) < radius M / 3 at hlt
      rcases hcircle x hx with hOuter | hInner
      · change dist x (center M) = radius M at hOuter
        have hd : 0 ≤ dist x (center M) := dist_nonneg
        linarith only [hd, hlt, hOuter]
      · change dist x (center M) = radius M / 3 at hInner
        exact (ne_of_lt hlt) hInner
    · intro x hx y hy
      rw [hint] at hx hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
      rw [hmuAnti u hu, hmuAnti w hw]
      exact hsame u hu w hw
  have hMv : IsValid M := ⟨by simpa only [hcardM] using hAv.1, hco, hhalf, Or.inr hWait⟩

  obtain ⟨hPc, hPcons⟩ := fbwn_principal (M := M) hA5 hAv hsec hcase rfl
  have hUni : ¬ (M.card = 5 ∧ IsUniAperiodic (extPts M ∪ principalReloc M) ∧
      (principalReloc M).card = 1 ∧
      ∃ q, FiveUniCand M (extPts M ∪ principalReloc M) (principalReloc M) q) := by
    rintro ⟨-, -, hOne, -⟩
    omega
  have hBi : ¬ (M.card = 5 ∧
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) := by
    rintro ⟨-, -, -, hnc, -⟩
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.1 hPc
    have hx : x ∈ principalReloc M := by rw [hpair]; simp
    have hy : y ∈ principalReloc M := by rw [hpair]; simp
    exact hnc x hx y hy (hPcons x hx y hy hxy)
  have hFive : finishSet5 M = finishSet M := by
    unfold finishSet5
    dsimp only
    rw [if_neg hUni, if_neg hBi]
  have hFirst := fbwn_tent_first (M := M) hA5 hAv hsec hcase rfl
  obtain ⟨hTargetImage, hReloc⟩ := fbwn_int_target (M := M) hA5 hAv hsec hcase rfl
  have hTent : tentativeFinish M = W.image (target A) := by
    unfold tentativeFinish
    rw [if_neg hFirst, hTargetImage, if_pos hReloc]
  have hFinish : finishSet M = W.image (target A) := by
    have hGuard : ¬ (IsLocked (extPts M ∪ tentativeFinish M) ∧
        IsUnlocking (extPts M ∪ tentativeFinish M) (tentativeFinish M) ∧
        FinishOverride M (tentativeFinish M)) := by
      rw [hTent]
      exact fbwn_override (M := M) hA5 hAv hsec hcase rfl
    unfold finishSet
    dsimp only
    rw [if_neg hGuard, hTent]
  have hBeq : B = (A \ W) ∪ W.image (target A) := by
    rw [hnext]
    change extPts M ∪ (intPts M).image (fiveFinish M) = _
    rw [five_finish_image_eq hMv, hFive, hFinish, hext]

  have hcE : center (A \ W) = center A := hmove.2.2.1
  have hrE : radius (A \ W) = radius A := hmove.2.2.2
  have hsedE : IsSED (A \ W) (center A) (radius A) := by
    have hr : radius (A \ W) ≠ 0 := by
      rw [hrE]
      exact (ft_radius_pos hAv).ne'
    simpa only [hcE, hrE] using wg_isSED_of_radius hr
  obtain ⟨-, -, -, hTargets⟩ := five_bi_walk_shape hA5 hAv hsec hvA hcase
  have hsedB : IsSED B (center A) (radius A) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [hBeq] at hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact (hsec x (Finset.mem_sdiff.1 hx).1).le
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
        exact (hTargets w hw).1.le
    · intro c r hcover
      exact hsedE.2 c r (fun x hx => hcover x (by
        rw [hBeq]
        exact Finset.mem_union_left _ hx))
  obtain ⟨hcB, hrB⟩ := wg_center_of_isSED hsedB
  exact ⟨hcB, hrB, hBeq⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
