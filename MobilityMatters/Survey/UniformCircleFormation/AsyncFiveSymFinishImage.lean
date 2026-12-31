module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveFinishCorr

@[expose] public section

/-!
# Five robots: the finish images are the finish set

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_finish_image_eq` | PROVED (Prop. 4.1.20, p. 30, with `finishSet5` of p. 74; `fsfi_uni_reloc` applies `ff5_uni_reloc` of AsyncFiveFinishCorr.lean; `fsfi_set_reloc` / `fsfi_finish_image` repeat `ff5_set_reloc` / `ff5_finish_spec`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Thin application of `ff5_uni_reloc` (AsyncFiveFinishCorr.lean): in the Uni-aperiodic five-robot branch, `{z}` is a relocation of the internal points of `S`. -/
theorem fsfi_uni_reloc {S : Finset P} (hS : IsValid S)
    (hcard : (principalReloc S).card = 1) {z : P}
    (hz : FiveUniFinishPt S (extPts S ∪ principalReloc S) (principalReloc S) z) :
    IsRelocation S {z} :=
  ff5_uni_reloc hS hcard hz

/-- Copy of the private `ff5_set_reloc` (AsyncFiveFinishCorr.lean). -/
theorem fsfi_set_reloc {S : Finset P} (hS : IsValid S) :
    IsRelocation S (finishSet5 S) := by
  unfold finishSet5
  dsimp only
  split_ifs with hU huniq hB hpair
  · exact fsfi_uni_reloc hS hU.2.2.1 (Classical.choose_spec huniq.exists)
  · exact five_std_finish_reloc hS
  · exact (Classical.choose_spec hpair.exists).1
  · exact five_std_finish_reloc hS
  · exact five_std_finish_reloc hS

/-- Second component of the private `ff5_finish_spec` (AsyncFiveFinishCorr.lean). -/
theorem fsfi_finish_image {S : Finset P} (hS : IsValid S)
    (hrel : IsRelocation S (finishSet5 S)) :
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
  rw [Finset.image_congr hval]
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

/-- For every valid configuration `S` (five-robot setting), the image of the interior points `intPts S` under the finish map `fiveFinish S` is exactly the finish set `finishSet5 S`. The proof combines `fsfi_set_reloc` (the finish set is a relocation of `S`) with `fsfi_finish_image` (whenever `finishSet5 S` is a relocation of `S`, the image of `intPts S` under `fiveFinish S` equals `finishSet5 S`). Source: Flocchini2017Uniform, Thm 5.4.3, pp. 74–75. -/
theorem five_finish_image_eq {S : Finset P} (hS : IsValid S) :
    (intPts S).image (fiveFinish S) = finishSet5 S := by
  exact fsfi_finish_image hS (fsfi_set_reloc hS)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
