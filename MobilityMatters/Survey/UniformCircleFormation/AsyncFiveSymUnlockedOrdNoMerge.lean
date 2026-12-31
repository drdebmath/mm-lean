module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRelocationOrder
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishLandedBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdMiddleCases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdSatisfied

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers and a proper analogy-class merger

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 (subtask of #1657) | `fsuo_merge_targets` | PROVED |

A proper merger in the principal relocation of the middle set forces the relocated set
to be equiangular. Indeed, in the aperiodic case equality of angle lists up to reversal
places every member of the analogy class in the axis-reflection orbit of a relocated
point. The principal relocation is itself invariant under that reflection. In the
equiangular case the finish rule keeps the principal relocation, so the resulting set
is equiangular and its target map fixes each point. Target transport across this link
and disjointness of the fixed and moving images identify the principal relocation with
the walker targets.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `T` is valid, every point lies on the smallest enclosing circle and `T` is equiangular, then every point of `T` lies on some axis of `T`: the unique angle list is invariant under rotation by one step, so the reflection through the point's own radius maps `T` to itself. -/
private theorem fsuom_all_on_axes {T : Finset P} (hT : IsValid T)
    (hon : ∀ x ∈ T, OnSEC T x) (hp : IsEquiangular T) :
    ∀ x ∈ T, OnSomeAxis T x := by
  intro x hx
  have hs : dot (x - center T) (x - center T) ≠ 0 := by
    rw [← inner_eq_dot]
    exact inner_self_ne_zero.2 (sub_ne_zero.2 (ft_ne_center hT hx))
  obtain ⟨L, hL⟩ := Finset.card_eq_one.1 hp
  have hα : ∀ y ∈ T, alphaSeq T y = L := fun y hy =>
    Finset.mem_singleton.1 (hL ▸ Finset.mem_image_of_mem _ hy)
  have hrot : (alphaSeq T x).rotate 1 = alphaSeq T x := by
    rw [← lcl_alpha_rot hT.2.1 hx 1, hα _ (fc_seq_mem hx 1), hα x hx]
  have hF := lcl_ref_img hT hon hx hx hs rfl (fac_rev_of_rot_one hrot)
  refine ⟨x - center T, ⟨sub_ne_zero.2 (ft_ne_center hT hx), ?_⟩, ?_⟩
  · conv_rhs => rw [← hF]
    exact Finset.image_congr (fun z _ => (mlgRef_reflect hs z).symm)
  · simp [OnLine, cross, mul_comm]

/-- For a valid, equiangular set `T` all of whose points lie on its smallest enclosing circle, the target map fixes every point: `target T x = x` for all `x ∈ T`. Every point is on an axis, which eliminates the first, second and fourth alternatives of the target construction by axis contradictions; the third alternative gives `target T x = x` directly, and when no construction witness exists the target is `x` by definition (`rfl`). -/
private theorem fsuom_target_self {T : Finset P} (hT : IsValid T)
    (hon : ∀ x ∈ T, OnSEC T x) (hp : IsEquiangular T) :
    ∀ x ∈ T, target T x = x := by
  have haxes := fsuom_all_on_axes hT hon hp
  obtain ⟨x₀, hx₀⟩ := ft_valid_nonempty hT
  obtain ⟨v, hv, -⟩ := haxes x₀ hx₀
  have hP : primeSet T = T := primeSet_eq_of_onSEC hT hon
  intro x hx
  unfold target
  split
  next h =>
    obtain ⟨σ, φ, τ', -, hσ, -, hcomp, hcase⟩ := Classical.choose_spec h
    have hE : x ∈ extPts T := Finset.mem_filter.mpr ⟨hx, hon x hx⟩
    rw [hcomp x hx, hσ x hE]
    rw [hP] at hcase
    rcases hcase with h₁ | h₂ | h₃ | h₄
    · exact (h₁.1 ⟨v, hv⟩).elim
    · exact (h₂.1 ⟨v, hv⟩).elim
    · exact h₃.2.2 x hx (haxes x hx)
    · exact (h₄.2.1 ⟨x, hx, haxes x hx⟩).elim
  next => rfl

/-- If `R` is a relocation of `M`, then the exterior points of `M` are disjoint from `R`. Write `R` as the image of a relocation map `f` and suppose some `f y` were exterior. The relocation condition puts `y` and `f y` in the same sector (`SameSector`, a strict clockwise-angle condition about `c = center M`): either `cw c y (f y) < cw c y e` for every exterior `e`, or `cw c (f y) y < cw c (f y) e` for every exterior `e`. Taking `e = f y`, the first gives `cw c y (f y) < cw c y (f y)`, and the second gives `cw c (f y) y < cw c (f y) (f y) = 0` (`fc_cw_self`), contradicting `0 ≤ cw c (f y) y` (`fc_cw_mem`). -/
private theorem fsuom_reloc_disjoint {M R : Finset P} (hR : IsRelocation M R) :
    Disjoint (extPts M) R := by
  obtain ⟨f, hf, rfl⟩ := hR
  refine Finset.disjoint_left.mpr (fun x hx h => ?_)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
  rcases (hf.2 y hy).2 with h | h
  · exact (lt_irrefl _) (h (f y) hx)
  · have := h (f y) hx
    rw [fc_cw_self] at this
    linarith [(fc_cw_mem (center M) (f y) y).1]

/-- Let `A → B` be a valid five-robot chain link with an axis `v` of `A`, equal target images of `A` and `B`, agreeing targets on the non-walkers, `A` not locked, no bi-finish guard case for the principal relocation, and walkers equal to the walkers on the smallest enclosing circle. Put `M` for the set with walkers moved to their anti-feet. If the principal relocation of `M` is properly contained in an analogy class of `extPts M ∪ principalReloc M`, then it equals the image of the walkers under `target A`. -/
theorem fsuo_merge_targets {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hW : fiveWalker A = walkersOnSEC A) :
    let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
    (∃ C, IsAnalogyClass (extPts M ∪ principalReloc M) C ∧ principalReloc M ⊂ C) →
      principalReloc M = (fiveWalker A).image (target A) := by
  classical
  obtain ⟨hA5, hAv, hon, hWne, hB⟩ := h
  set W := fiveWalker A with hWdef
  intro M hmerge
  change B = extPts M ∪ (intPts M).image (fiveFinish M) at hB
  let rad := fun x => if x ∈ W then antiFoot A x else x
  have hWsub : W ⊆ A := fun _ hx => (Finset.mem_filter.1 hx).1
  have himp : IsImprovable A W := by
    have hne : (walkersOnSEC A).Nonempty := hW ▸ hWne
    have hn : ¬ numClasses A ≤ 1 := by
      intro hn
      simp [walkersOnSEC, hn] at hne
    have hWpick : walkersOnSEC A = pickClass A (IsImprovable A) := by
      rw [walkersOnSEC, ite_eq_right hn, ite_eq_left hu]
    rw [hW, hWpick]
    rw [hWpick] at hne
    by_cases hF : (A.filter fun x => IsImprovable A (analogyClass A x)).Nonempty
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hF.image (mu A)))
      rw [pickClass, dite_eq_left hF, ← he]
      exact (Finset.mem_filter.mp hx).2
    · exact absurd hne (by rw [pickClass, dite_eq_right hF]; simp)
  obtain ⟨himg, hinj, -, hMc, hMnCR, hMnHD, hMon, -, -, hintEq, hext, hWR⟩ :=
    movable_class_radial_geometry hAv hon himp.1
  change A.image rad = M at himg
  have hAne := ft_valid_nonempty hAv
  have hM5 : M.card = 5 := by rw [← himg, Finset.card_image_of_injOn hinj, hA5]
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hMready : IsReady M := by
    refine ⟨fun x hx => (hMon x hx).imp id (fun e => le_of_eq e), W, hWR, ?_⟩
    rw [hext, Finset.sdiff_union_of_subset hWsub]
    exact himp.1.1
  have hMv : IsValid M := ⟨by omega, hMnCR, hMnHD, Or.inl hMready⟩
  set R := principalReloc M with hRdef
  set T := extPts M ∪ R with hTdef
  have hRr : IsRelocation M R := (std_principalReloc_spec hMv).1
  obtain ⟨hTv, hTon⟩ := std_relocation_valid hMv hRr
  have hTne := ft_valid_nonempty hTv
  have hRne : R.Nonempty := by
    obtain ⟨f, -, h⟩ := hRr
    rw [h, hintEq]
    exact (hWne.image _).image _
  have hT5 : T.card = 5 := by
    have hd := fsuom_reloc_disjoint hRr
    obtain ⟨f, hf, h⟩ := hRr
    rw [hTdef, Finset.card_union_of_disjoint hd, h,
      Finset.card_image_of_injOn hf.1, extPts, intPts, Finset.card_filter_add_card_filter_not, hM5]
  have hs : dot v v ≠ 0 := by
    rw [← inner_eq_dot]
    exact inner_self_ne_zero.2 hvA.1
  let F := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)
  have hFA : A.image F.toLocal = A := by
    change A.image (mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal = A
    rw [show (mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal =
      reflect (center A) v from funext (mlgRef_reflect hs)]
    exact hvA.2
  have hWF : W.image F.toLocal = W := by
    obtain ⟨w, hw, hWw⟩ := himp.1.1
    have hmu := mu_frame F hAne hAv.2.1 hw
    rw [hFA] at hmu
    have hclass := analogyClass_frame F hAne hAv.2.1 hw
    rw [hFA] at hclass
    have he : analogyClass A (F.toLocal w) = analogyClass A w := by
      unfold analogyClass
      rw [hmu]
    rw [hWw, ← hclass, he]
  have hanti (z : P) : antiFoot A (F.toLocal z) = F.toLocal (antiFoot A z) := by
    have he := antiFoot_frame F hAne z
    rwa [hFA] at he
  have hMF : M.image F.toLocal = M := by
    have hI : (W.image (antiFoot A)).image F.toLocal =
        (W.image F.toLocal).image (antiFoot A) := by
      rw [Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro z _
      simp only [Function.comp, hanti]
    change ((A \ W) ∪ W.image (antiFoot A)).image F.toLocal =
      (A \ W) ∪ W.image (antiFoot A)
    rw [Finset.image_union, hI, hWF, Finset.image_sdiff _ _ (frame_injective F), hFA, hWF]
  have hEF : (extPts M).image F.toLocal = extPts M := by
    have he := extPts_frame F hMne
    rw [hMF] at he
    exact he.symm
  have hRF : R.image F.toLocal = R := by
    have he := std_principalReloc_frame F hMv
    rw [hMF] at he
    exact he.symm
  have hTF : T.image F.toLocal = T := by rw [hTdef, Finset.image_union, hEF, hRF]
  have hdet : ¬ 0 < F.R.det := mlgRef_det hs rfl
  have hβ (x : P) (hx : x ∈ T) : betaSeq T x = alphaSeq T (F.toLocal x) := by
    have he := alphaSeq_frame F hTne hTv.2.1 hx
    rw [ite_eq_right hdet, hTF] at he
    exact he.symm
  have hEq : IsEquiangular T := by
    rcases fslb_period hT5 hTv.2.1 with h₁ | h₅
    · exact h₁
    have hαinj : Set.InjOn (alphaSeq T) T := by
      apply Finset.card_image_iff.mp
      change period T = T.card
      rw [h₅, hT5]
    obtain ⟨C, ⟨z, hz, rfl⟩, hsub⟩ := hmerge
    obtain ⟨x, hx⟩ := hRne
    have hμx := (Finset.mem_filter.mp (hsub.le hx)).2
    have hxT : x ∈ T := Finset.mem_union_right _ hx
    exfalso
    apply hsub.not_ge
    intro y hy
    obtain ⟨hyT, hμy⟩ := Finset.mem_filter.mp hy
    have hμ : mu T y = mu T x := hμy.trans hμx.symm
    have hFyT : F.toLocal y ∈ T := hTF ▸ Finset.mem_image_of_mem _ hyT
    have hFxR : F.toLocal x ∈ R := hRF ▸ Finset.mem_image_of_mem _ hx
    have hFxT : F.toLocal x ∈ T := Finset.mem_union_right _ hFxR
    rcases lcl_mu_cases T y with hy₁ | hy₁ <;> rcases lcl_mu_cases T x with hx₁ | hx₁
    · have he := hαinj hyT hxT (hy₁.symm.trans (hμ.trans hx₁))
      rwa [he]
    · rw [hβ x hxT] at hx₁
      have he := hαinj hyT hFxT (hy₁.symm.trans (hμ.trans hx₁))
      rwa [he]
    · rw [hβ y hyT] at hy₁
      have he := hαinj hFyT hxT (hy₁.symm.trans (hμ.trans hx₁))
      have hy' : y ∈ R := by
        have : F.toLocal y ∈ R := he ▸ hx
        rw [← hRF] at this
        obtain ⟨u, hu, he'⟩ := Finset.mem_image.mp this
        rwa [← (frame_injective F he')]
      exact hy'
    · rw [hβ y hyT] at hy₁
      rw [hβ x hxT] at hx₁
      have he := frame_injective F (hαinj hFyT hFxT (hy₁.symm.trans (hμ.trans hx₁)))
      rwa [he]
  have htent : tentativeFinish M = R := by
    unfold tentativeFinish
    exact ite_eq_left hmerge
  have hTnk : ¬ IsLocked T := by
    intro h
    have h₁ : numClasses T = 1 := fsuomc_equi_numClasses hTne hEq
    exact (ne_of_lt h.1) h₁.symm
  have hF : finishSet5 M = R := by
    unfold finishSet5
    dsimp only
    rw [ite_eq_right, ite_eq_right (fun h => hguard h.2)]
    · unfold finishSet
      simp only [htent, ← hTdef]
      exact ite_eq_right (fun h => hTnk h.1)
    · rintro ⟨-, h, -, -⟩
      have ha : period T = T.card := h.1
      change period T = 1 at hEq
      omega
  have hEne : (extPts M).Nonempty := by
    rw [hext, Finset.sdiff_nonempty]
    exact fun h => himp.1.2.1 (Finset.Subset.antisymm hWsub h)
  obtain ⟨e, he⟩ := hEne
  obtain ⟨g, hg⟩ := fro_finish_corr hMv (hF ▸ hRr : IsRelocation M (finishSet5 M))
  have hfinish (x : P) (hx : x ∈ intPts M) : fiveFinish M x = g x := by
    have hnE : x ∉ extPts M := fun h => (fc_int_mem hx).2 (fc_ext_mem h).2
    have hn : ∃! y, ∃ g', IsFinishCorr M g' (finishSet5 M) ∧ g' x = y := by
      refine ⟨g x, ⟨g, hg, rfl⟩, ?_⟩
      rintro y ⟨g', hg', rfl⟩
      have heq := fsuo_iso_unique hMnCR hg'.1 hg.1 (fc_ext_mem he).1
        (by simp only [ite_eq_left he]) x (fc_int_mem hx).1
      simpa only [ite_eq_right hnE] using heq
    rw [fiveFinish, dite_eq_left hn]
    exact hn.unique (Classical.choose_spec hn.exists) ⟨g, hg, rfl⟩
  have hEqB : B = T := by
    have hi := fsuo_iso_image hg.1
    rw [hF] at hi
    rw [hB, hTdef, ← hi]
    ext x
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact ⟨x, (fc_ext_mem h).1, by simp only [ite_eq_left h]⟩
      · exact ⟨y, (fc_int_mem hy).1, by
          rw [ite_eq_right (fun h => (fc_int_mem hy).2 (fc_ext_mem h).2), hfinish y hy]⟩
    · rintro ⟨y, hy, rfl⟩
      by_cases he : y ∈ extPts M
      · simpa only [ite_eq_left he] using (Or.inl he :
          y ∈ extPts M ∨ ∃ z ∈ intPts M, fiveFinish M z = y)
      · have hi : y ∈ intPts M := Finset.mem_filter.mpr
          ⟨hy, fun h => he (Finset.mem_filter.mpr ⟨hy, h⟩)⟩
        rw [ite_eq_right he]
        exact Or.inr ⟨y, hi, hfinish y hi⟩
  have htB : ∀ x ∈ B, target B x = x := by
    rw [hEqB]
    exact fsuom_target_self hTv hTon hEq
  have hTB : B.image (target B) = B := by
    conv_rhs => rw [← Finset.image_id (s := B)]
    exact Finset.image_congr htB
  have htE : (extPts M).image (target A) = extPts M := by
    conv_rhs => rw [← Finset.image_id (s := extPts M)]
    apply Finset.image_congr
    intro x hx
    exact (hfix x (hext ▸ hx)).trans (htB x (hEqB ▸ Finset.mem_union_left R hx))
  have hK : extPts M ∪ W = A := by
    rw [hext, Finset.sdiff_union_of_subset hWsub]
  have hwhole : extPts M ∪ W.image (target A) = extPts M ∪ R := by
    calc
      _ = (extPts M).image (target A) ∪ W.image (target A) := by rw [htE]
      _ = B := by rw [← Finset.image_union, hK, ht, hTB]
      _ = _ := hEqB
  have hTin : Set.InjOn (target A) A := (fsuo_target_iso hAv hon hvA).1.injOn
  have hd : Disjoint (extPts M) (W.image (target A)) := by
    rw [← htE]
    refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hy
    obtain ⟨heA, heW⟩ := Finset.mem_sdiff.mp (hext ▸ he)
    exact heW ((hTin (hWsub hw) heA heq) ▸ hw)
  ext x
  constructor
  · intro hx
    have h : x ∈ extPts M ∪ W.image (target A) := hwhole ▸ Finset.mem_union_right _ hx
    exact (Finset.mem_union.mp h).resolve_left (fun he => Finset.disjoint_left.mp (fsuom_reloc_disjoint hRr) he hx)
  · intro hx
    have h : x ∈ extPts M ∪ R := hwhole ▸ Finset.mem_union_right _ hx
    exact (Finset.mem_union.mp h).resolve_left (fun he => Finset.disjoint_left.mp hd he hx)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
