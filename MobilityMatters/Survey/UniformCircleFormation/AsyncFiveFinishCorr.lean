module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishFallbackReloc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishPrincipalAnalogous
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishTargetAnalogous

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: finish-line correspondence and analogy

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.

| Source | Lean statement | Status |
| --- | --- | --- |
| Prop. 4.1.20 and Thm. 5.4.3, p. 74 | `fiveFinish_corr` | PROVED (component RulesOk field, n = 5): derived from the finish-set relocation, including the default branch subtask |
| Prop. 4.1.22 and Thm. 5.4.3, p. 74 | `fiveFinish_analogous` | PROVED (component RulesOk field, n = 5): derived from the principal and target analogy subtasks in the default branch |

In the five-robot Uni-aperiodic branch, reachability keeps the chosen antipode within the
sole occupied sector. In the Bi-aperiodic branch the chosen pair comes with a relocation
and analogy-class witness. Ordering each sector and anchoring the correspondence at an
external point give existence and uniqueness in all branches.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Uni-aperiodic five-robot branch of `finishSet5`: if `S` is valid, `principalReloc S` has one point, and `z` is a `FiveUniFinishPt` of `S` for `extPts S ∪ principalReloc S` and `principalReloc S`, then the singleton `{z}` is a relocation of the internal points of `S` (`IsRelocation S {z}`). -/
theorem ff5_uni_reloc {S : Finset P} (hS : IsValid S)
    (hcard : (principalReloc S).card = 1) {z : P}
    (hz : FiveUniFinishPt S (extPts S ∪ principalReloc S) (principalReloc S) z) :
    IsRelocation S {z} := by
  obtain ⟨f, hf, hPr⟩ := (std_principalReloc_spec hS).1
  have hIcard : (intPts S).card = 1 := by
    rwa [hPr, Finset.card_image_of_injOn hf.1] at hcard
  obtain ⟨x, hI⟩ := Finset.card_eq_one.1 hIcard
  have hx : x ∈ intPts S := by rw [hI]; exact Finset.mem_singleton_self x
  have hp : f x ∈ principalReloc S := by
    rw [hPr]
    exact Finset.mem_image_of_mem f hx
  have hxp := (hf.2 x hx).2
  have hpE := fr_sameSector_ne hxp
  have hsec := isRelocation_onSEC (std_principalReloc_spec hS).1
  have hcen := (ft_center_radius (ft_valid_nonempty hS) Finset.subset_union_left hsec).1
  obtain ⟨q, hq, rfl, -⟩ := hz
  have hreach := (hq.2 (f x) hp).2
  rw [Reachable, hcen] at hreach
  have hsub : extPts S ⊆ (extPts S ∪ principalReloc S).erase (f x) :=
    fun e he => Finset.mem_erase.2 ⟨fun h => hpE (h ▸ he), Finset.mem_union_left _ he⟩
  have hpz : SameSector (center S) (extPts S) (f x) (antipode S q) := by
    rcases hreach with h | h
    · exact Or.inl fun e he => h e (hsub he)
    · exact Or.inr fun e he => h e (hsub he)
  obtain ⟨e, he⟩ := fs_ext_nonempty hS
  refine ⟨fun _ => antipode S q, ⟨?_, ?_⟩, ?_⟩
  · rw [hI, Finset.coe_singleton]
    exact Set.injOn_singleton _ _
  · intro y hy
    have hyx : y = x := Finset.mem_singleton.1 (hI ▸ hy)
    subst y
    exact ⟨antipode_onSEC (hsec q hq.1), mht_trans he hxp.symm hpz⟩
  · rw [hI, Finset.image_singleton]

/-- For a valid `S`, the five-robot finish set `finishSet5 S` is a relocation of the internal points of `S` (`IsRelocation S (finishSet5 S)`), in every branch of the definition of `finishSet5`. -/
private theorem ff5_set_reloc {S : Finset P} (hS : IsValid S) :
    IsRelocation S (finishSet5 S) := by
  unfold finishSet5
  dsimp only
  split_ifs with hU huniq hB hpair
  · exact ff5_uni_reloc hS hU.2.2.1 (Classical.choose_spec huniq.exists)
  · exact five_std_finish_reloc hS
  · exact (Classical.choose_spec hpair.exists).1
  · exact five_std_finish_reloc hS
  · exact five_std_finish_reloc hS

/-- Points of an analogy class `A` of `T` (`IsAnalogyClass T A`) induce the same angle sequence: if `x` and `y` both lie in `A`, then `mu T x = mu T y`. -/
private theorem ff5_class_analogous {T A : Finset P} (hA : IsAnalogyClass T A)
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) : mu T x = mu T y := by
  obtain ⟨z, -, h⟩ := hA
  rw [h] at hx hy
  exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm

/-- For a valid and ready `S` (`IsValid S` and `IsReady S`), all points of the tentative finish set `tentativeFinish S` induce the same angle sequence in `extPts S ∪ tentativeFinish S`: for `x, y ∈ tentativeFinish S`, `mu (extPts S ∪ tentativeFinish S) x = mu (extPts S ∪ tentativeFinish S) y`. -/
private theorem ff5_tentative_analogous {S : Finset P} (hS : IsValid S) (hR : IsReady S) :
    ∀ x ∈ tentativeFinish S, ∀ y ∈ tentativeFinish S,
      mu (extPts S ∪ tentativeFinish S) x = mu (extPts S ∪ tentativeFinish S) y := by
  unfold tentativeFinish
  split_ifs with hP hT
  · obtain ⟨C, hC, hsub⟩ := hP
    exact fun x hx y hy => ff5_class_analogous hC (hsub.1 hx) (hsub.1 hy)
  · exact five_target_analogous hS hR (five_principal_analogous hS hR) hP hT
  · exact five_principal_analogous hS hR

/-- For a valid and ready `S` (`IsValid S` and `IsReady S`), all points of the standard finish set `finishSet S` induce the same angle sequence in `extPts S ∪ finishSet S`: for `x, y ∈ finishSet S`, `mu (extPts S ∪ finishSet S) x = mu (extPts S ∪ finishSet S) y`. -/
private theorem ff5_std_analogous {S : Finset P} (hS : IsValid S) (hR : IsReady S) :
    ∀ x ∈ finishSet S, ∀ y ∈ finishSet S,
      mu (extPts S ∪ finishSet S) x = mu (extPts S ∪ finishSet S) y := by
  rcases sfc_finishSet_cases S with h | ⟨z, h⟩ | h
  · rw [h]
    exact ff5_tentative_analogous hS hR
  · rw [h]
    intro x hx y hy
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
  · exact fun x hx y hy => ff5_class_analogous h hx hy

/-- For a valid and ready `S` (`IsValid S` and `IsReady S`), all points of the five-robot finish set `finishSet5 S` induce the same angle sequence in `extPts S ∪ finishSet5 S`: for `x, y ∈ finishSet5 S`, `mu (extPts S ∪ finishSet5 S) x = mu (extPts S ∪ finishSet5 S) y`. -/
private theorem ff5_set_analogous {S : Finset P} (hS : IsValid S) (hR : IsReady S) :
    ∀ x ∈ finishSet5 S, ∀ y ∈ finishSet5 S,
      mu (extPts S ∪ finishSet5 S) x = mu (extPts S ∪ finishSet5 S) y := by
  unfold finishSet5
  dsimp only
  split_ifs with hU huniq hB hpair
  · intro x hx y hy
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
  · exact ff5_std_analogous hS hR
  · exact fun x hx y hy => ff5_class_analogous (Classical.choose_spec hpair.exists).2.2.2 hx hy
  · exact ff5_std_analogous hS hR
  · exact ff5_std_analogous hS hR

/-- For a valid `S` with `finishSet5 S` a relocation of the internal points (`IsRelocation S (finishSet5 S)`), the five-robot finish rule `fiveFinish S` is a finish correspondence onto `finishSet5 S` (`IsFinishCorr S (fiveFinish S) (finishSet5 S)`), and the image of `intPts S` under `fiveFinish S` is exactly `finishSet5 S`. -/
private theorem ff5_finish_spec {S : Finset P} (hS : IsValid S) (hrel : IsRelocation S (finishSet5 S)) :
    IsFinishCorr S (fiveFinish S) (finishSet5 S) ∧
      (intPts S).image (fiveFinish S) = finishSet5 S := by
  obtain ⟨g, hg⟩ := fs_corr_of_reloc hS hrel
  obtain ⟨e, he⟩ := fs_ext_nonempty hS
  have huniq (g' : P → P) (hg' : IsFinishCorr S g' (finishSet5 S)) (x : P) (hx : x ∈ intPts S) :
      g' x = g x := by
    have heq := fs_orderIso_eq hS.2.1 hg'.1 hg.1 (fc_ext_mem he).1
      (by simp only [he, ite_true])
    have hxE : x ∉ extPts S := fun h => (fc_int_mem hx).2 (fc_ext_mem h).2
    simpa only [hxE, ite_false] using heq x (fc_int_mem hx).1
  have hval (x : P) (hx : x ∈ intPts S) : fiveFinish S x = g x := by
    have h : ∃! y, ∃ g', IsFinishCorr S g' (finishSet5 S) ∧ g' x = y :=
      ⟨g x, ⟨g, hg, rfl⟩, fun y ⟨g', hg', hy⟩ => by rw [← hy]; exact huniq g' hg' x hx⟩
    unfold fiveFinish
    rw [dite_eq_left h]
    obtain ⟨g', hg', hy⟩ := Classical.choose_spec h.exists
    rw [← hy]
    exact huniq g' hg' x hx
  have hfun : Set.EqOn (fun x => if x ∈ extPts S then x else fiveFinish S x)
      (fun x => if x ∈ extPts S then x else g x) (S : Set P) := by
    intro x hx
    by_cases he' : x ∈ extPts S
    · simp only [he', ite_true]
    · simp only [he', ite_false]
      exact hval x (sro_mem_int hx he')
  constructor
  · refine ⟨⟨hg.1.1.congr hfun.symm, fun x hx => ?_⟩, fun x hx => ?_⟩
    · exact (hfun (fc_next_mem hx)).trans
        ((hg.1.2 x hx).trans (congrArg _ (hfun hx).symm))
    · rw [hval x hx]
      exact hg.2 x hx
  · rw [Finset.image_congr hval]
    ext z
    constructor
    · rintro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact (sro_corr_mem hg hx).1
    · intro hz
      have hzE : z ∉ extPts S := by
        obtain ⟨f, hf, hF⟩ := hrel
        rw [hF] at hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact fr_sameSector_ne (hf.2 x hx).2
      obtain ⟨x, hx, rfl⟩ := sro_corr_surj hg hz hzE
      exact Finset.mem_image_of_mem _ hx

/-- `RulesOk.finish_corr` for `fiveFinish` at `n = 5` (Proposition 4.1.20). -/
theorem fiveFinish_corr : ∀ S : Finset P, S.card = 5 → IsValid S → IsReady S →
    IsFinishCorr S (fiveFinish S) ((intPts S).image (fiveFinish S)) ∧
      ∀ x ∈ intPts S, OnSEC S (fiveFinish S x) := by
  intro S _ hS _
  have hrel := ff5_set_reloc hS
  obtain ⟨hc, hi⟩ := ff5_finish_spec hS hrel
  refine ⟨by rwa [hi], fun x hx => fr_reloc_onSEC hrel ?_⟩
  rw [← hi]
  exact Finset.mem_image_of_mem _ hx

/-- `RulesOk.finish_analogous` for `fiveFinish` at `n = 5` (Proposition 4.1.22). -/
theorem fiveFinish_analogous : ∀ S : Finset P, S.card = 5 → IsValid S → IsReady S →
    ∀ x ∈ (intPts S).image (fiveFinish S), ∀ y ∈ (intPts S).image (fiveFinish S),
      mu (extPts S ∪ (intPts S).image (fiveFinish S)) x =
        mu (extPts S ∪ (intPts S).image (fiveFinish S)) y := by
  intro S _ hS hR
  rw [(ff5_finish_spec hS (ff5_set_reloc hS)).2]
  exact ff5_set_analogous hS hR

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
