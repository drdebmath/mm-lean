module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishActualCorr
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishEquivariant

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: finish lines are reached and stable

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `fiveFinish S` moves `x`, then a finish correspondence from `S` onto `finishSet5 S` exists. -/
private theorem ffr_finish_exists {S : Finset P} {x : P} (hx : fiveFinish S x ≠ x) :
    ∃ g, IsFinishCorr S g (finishSet5 S) := by
  unfold fiveFinish at hx
  split at hx
  next h =>
    obtain ⟨g, hg, -⟩ := Classical.choose_spec h.exists
    exact ⟨g, hg⟩
  next => exact (hx rfl).elim

/-- For a valid `S`, any finish correspondence `g` onto `finishSet5 S` determines `fiveFinish S` on interior points: `fiveFinish S x = g x`. -/
private theorem ffr_finish_value {S : Finset P} (hS : IsValid S) {g : P → P}
    (hg : IsFinishCorr S g (finishSet5 S)) {x : P} (hx : x ∈ intPts S) :
    fiveFinish S x = g x := by
  obtain ⟨e, he⟩ := fs_ext_nonempty hS
  obtain ⟨hxS, hxE⟩ := sro_int_mem hx
  have hu (k : P → P) (hk : IsFinishCorr S k (finishSet5 S)) : k x = g x := by
    have hh := fs_orderIso_eq hS.2.1 hk.1 hg.1 (fc_ext_mem he).1
      (by simp only [he, ite_true])
    simpa only [hxE, ite_false] using hh x hxS
  have h : ∃! y, ∃ k, IsFinishCorr S k (finishSet5 S) ∧ k x = y :=
    ⟨g x, ⟨g, hg, rfl⟩, fun y ⟨k, hk, hky⟩ => hky ▸ hu k hk⟩
  unfold fiveFinish
  rw [dite_eq_left h]
  obtain ⟨k, hk, hky⟩ := Classical.choose_spec h.exists
  exact hky.symm.trans (hu k hk)

/-- For a valid `S` with a finish correspondence onto `finishSet5 S`, the image of the interior points under `fiveFinish S` is `finishSet5 S` minus the exterior points. -/
private theorem ffr_image_of_corr {S : Finset P} (hS : IsValid S) {g : P → P}
    (hg : IsFinishCorr S g (finishSet5 S)) :
    (intPts S).image (fiveFinish S) = finishSet5 S \ extPts S := by
  rw [Finset.image_congr (fun _ hx => ffr_finish_value hS hg hx)]
  ext q
  rw [Finset.mem_image, Finset.mem_sdiff]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ sro_corr_mem hg hx,
    fun ⟨hq, hqE⟩ => sro_corr_surj hg hq hqE⟩

/-- Transfers a target map from `B` to `A` by composition: if `A` and `B` are ready with the same prime set, centre, radius, size, exterior points and pools, and `g` is an order isomorphism fixing the exterior points, then `τ ∘ g` is a target map of `A` whenever `τ` is one of `B`. -/
private theorem ffr_target_comp {A B : Finset P} (hA : IsReady A) (hB : IsReady B)
    (hT : primeSet A = primeSet B) (hc : center A = center B) (hr : radius A = radius B)
    (hn : A.card = B.card) (hE : extPts A = extPts B) (hpool : ∀ T, pool2 A T = pool2 B T)
    {g τ : P → P} (hg : IsOrderIso A B g) (hgE : ∀ x ∈ extPts A, g x = x)
    (hτ : IsTargetMap B τ) : IsTargetMap A (τ ∘ g) := by
  obtain ⟨σ, φ, τ', hσ, hσE, hτ', hτg, hcase⟩ := hτ
  unfold IsTargetMap
  refine ⟨σ ∘ g, φ, τ', ?_⟩
  dsimp only
  rw [hT, hc, hr, hn, hpool, hE]
  have hσg := mlg_iso_comp hg hσ
  refine ⟨hσg, fun x hx => ?_, hτ', fun x hx => hτg _ (hg.1.mapsTo hx), ?_⟩
  · have hxA : x ∈ extPts A := hE.symm ▸ hx
    exact (congrArg σ (hgE x hxA)).trans (hσE x hx)
  · rcases hcase with h | h | h | h
    · exact (h.2.1 hB).elim
    · exact Or.inr (Or.inl ⟨h.1, hA, h.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- For a valid `S` with no target map, `tentativeFinish S` equals `principalReloc S`. -/
private theorem ffr_tentative_of_no_target {S : Finset P} (hS : IsValid S)
    (h : ¬ ∃ τ, IsTargetMap S τ) : tentativeFinish S = principalReloc S := by
  have hid : target S = id := by funext x; simp only [target, dite_eq_right h, id_eq]
  have hi : (intPts S).image (target S) = intPts S := by rw [hid, Finset.image_id]
  unfold tentativeFinish
  rw [hi]
  split
  · rfl
  · split
    next hRel =>
      have hempty : intPts S = ∅ := Finset.eq_empty_iff_forall_notMem.2
        (fun x hx => (fc_int_mem hx).2 (fr_reloc_onSEC hRel hx))
      obtain ⟨f, -, hf⟩ := (std_principalReloc_spec hS).1
      rw [hf, hempty, Finset.image_empty]
    next => rfl

/-- The five-robot finish set uses only data preserved by an in-sector order-preserving move. -/
private theorem ffr_set_stable {S S' : Finset P} (hn : S.card = 5) (hn' : S'.card = 5)
    (hS : IsValid S) (hR : IsReady S) (hS' : IsValid S') (hR' : IsReady S')
    (hE : extPts S' = extPts S) {g : P → P} (hg : IsOrderIso S S' g)
    (hgE : ∀ x ∈ extPts S, g x = x)
    (hs : ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x)) :
    finishSet5 S' = finishSet5 S := by
  obtain ⟨hc, hr, hrel⟩ := fs_move_sed hS hR hS' hR' hE ⟨g, hg, hgE, hs⟩
  have hRel : IsRelocation S' = IsRelocation S := funext fun R => propext (hrel R)
  have hPR : IsPrincipalRelocation S' = IsPrincipalRelocation S := by
    funext R
    unfold IsPrincipalRelocation
    rw [hRel, hE]
  have hP : principalReloc S' = principalReloc S := by unfold principalReloc; rw [hPR]
  have hT : primeSet S' = primeSet S := by unfold primeSet; rw [ite_eq_left hR', ite_eq_left hR, hE, hP]
  have hpool (T : Finset P) : pool2 S' T = pool2 S T := by unfold pool2; simp only [hE, hRel]
  have hnEq : S'.card = S.card := hn'.trans hn.symm
  let k := Function.invFunOn g (S : Set P)
  have hk (y : P) (hy : y ∈ S') : k y ∈ S ∧ g (k y) = y :=
    ⟨Function.invFunOn_mem (hg.1.surjOn hy), Function.invFunOn_eq (hg.1.surjOn hy)⟩
  have hkg (x : P) (hx : x ∈ S) : k (g x) = x := hg.1.injOn.leftInvOn_invFunOn hx
  have hkiso : IsOrderIso S' S k := by
    refine ⟨⟨fun y hy => (hk y hy).1, ?_, fun x hx => ⟨g x, hg.1.mapsTo hx, hkg x hx⟩⟩, ?_⟩
    · intro y hy z hz eq
      rw [← (hk y hy).2, ← (hk z hz).2, eq]
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hg.1.surjOn hy
      rw [← hg.2 x hx, hkg _ (fc_next_mem hx), hkg x hx]
  have hkE (x : P) (hx : x ∈ extPts S') : k x = x := by
    rw [hE] at hx
    simpa only [hgE x hx] using hkg x (fc_ext_mem hx).1
  have htent : tentativeFinish S' = tentativeFinish S := by
    by_cases hex : ∃ τ, IsTargetMap S τ
    · obtain ⟨τ, hτ⟩ := hex
      have ht' := ffr_target_comp hR' hR hT hc hr hnEq hE hpool hkiso hkE hτ
      have hint : intPts S' = (intPts S).image g := by
        ext x
        rw [Finset.mem_image]
        constructor
        · intro hx
          obtain ⟨y, hy, rfl⟩ := hg.1.surjOn (fc_int_mem hx).1
          obtain ⟨-, hge⟩ := sro_int_mem hx
          refine ⟨y, sro_mem_int hy ?_, rfl⟩
          intro hyE
          rw [hgE y hyE, hE] at hge
          exact hge hyE
        · rintro ⟨y, hy, rfl⟩
          apply sro_mem_int (hg.1.mapsTo (fc_int_mem hy).1)
          exact fun he => (fr_sameSector_ne (hs y hy)) (hE ▸ he)
      have himg : (intPts S').image (target S') = (intPts S).image (target S) := by
        rw [hint, Finset.image_image]
        apply Finset.image_congr
        intro x hx
        have hxS := (fc_int_mem hx).1
        change target S' (g x) = target S x
        rw [ft_target_eq hS' ht' (g x) (hg.1.mapsTo hxS), ft_target_eq hS hτ x hxS]
        exact congrArg τ (hkg x hxS)
      unfold tentativeFinish
      rw [hP, hE, himg, hRel]
    · have hex' : ¬ ∃ τ, IsTargetMap S' τ := by
        rintro ⟨τ, hτ⟩
        exact hex ⟨τ ∘ g,
          ffr_target_comp hR hR' hT.symm hc.symm hr.symm hnEq.symm hE.symm
            (fun T => (hpool T).symm) hg hgE hτ⟩
      rw [ffr_tentative_of_no_target hS' hex', ffr_tentative_of_no_target hS hex, hP]
  have hAnti : antipode S' = antipode S := by funext x; unfold antipode; rw [hc]
  have hAnt : Antipodal S' = Antipodal S := by funext x y; simp only [Antipodal, OnSEC, hc, hr]
  have hUF : UniFinishPt S' = UniFinishPt S := by
    funext T R q
    simp only [UniFinishPt, hAnti]
  have hFO : FinishOverride S' = FinishOverride S := by
    funext R
    simp only [FinishOverride, hn, hn', le_refl, true_or]
  have hStd : finishSet S' = finishSet S := by
    rw [sfc_finishSet_eq, sfc_finishSet_eq, htent, hE, hFO, hUF, hRel, hAnt]
  have hCand : FiveUniCand S' = FiveUniCand S := by
    funext T R q
    simp only [FiveUniCand, hAnti]
  have hUni : FiveUniFinishPt S' = FiveUniFinishPt S := by
    funext T R q
    simp only [FiveUniFinishPt, hCand, hAnti]
  simp only [finishSet5, hn, hn', hE, hP, hCand, hUni, hRel, hAnt, hStd]

/-- `RulesOk.finish_reach` for `fiveFinish` at `n = 5` (Proposition 4.1.21). -/
theorem fiveFinish_reach : ∀ S : Finset P, S.card = 5 → IsValid S → IsReady S →
    (∃ x ∈ intPts S, ¬ OnFinishLine fiveFinish S x) →
      ∃ x ∈ intPts S, ¬ OnFinishLine fiveFinish S x ∧ ReachesFinish fiveFinish S x := by
  intro S _ hS hR
  rintro ⟨x, hx, hOff⟩
  have hn : fiveFinish S x ≠ x := by
    intro h
    apply hOff
    rw [OnFinishLine, h]
  obtain ⟨g, hg⟩ := ffr_finish_exists hn
  have hxOff : ¬ SameRay ℝ (x - center S) (g x - center S) := by
    rw [← ffr_finish_value hS hg hx]
    exact hOff
  obtain ⟨y, hy, hyOff, hreach⟩ :=
    fs_reach hS hR (ffe_finishSet5_sec hS) g hg ⟨x, hx, hxOff⟩
  have heq := ffr_finish_value hS hg hy
  refine ⟨y, hy, ?_, ?_⟩
  · simpa only [OnFinishLine, heq] using hyOff
  · simpa only [ReachesFinish, finishTarget, heq] using hreach

/-- `RulesOk.finish_stable` for `fiveFinish` at `n = 5` (proof of Lemma 5.3.10). -/
theorem fiveFinish_stable : ∀ S S' : Finset P, S.card = 5 → S'.card = 5 → IsValid S → IsReady S →
    IsValid S' → IsReady S' → extPts S' = extPts S →
    (∃ g, IsOrderIso S S' g ∧ (∀ x ∈ extPts S, g x = x) ∧
      ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x)) →
    (intPts S').image (fiveFinish S') = (intPts S).image (fiveFinish S) := by
  rintro S S' hn hn' hS hR hS' hR' hE ⟨g, hg, hgE, hs⟩
  obtain ⟨f, hf⟩ := fiveFinish_has_corr hn hS hR
  obtain ⟨f', hf'⟩ := fiveFinish_has_corr hn' hS' hR'
  rw [ffr_image_of_corr hS hf, ffr_image_of_corr hS' hf', hE,
    ffr_set_stable hn hn' hS hR hS' hR' hE hg hgE hs]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
