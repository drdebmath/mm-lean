module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinishGeom

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.3.10, Move to Finish Line from SEC/3

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.10 pp. 65-66 (Procedure Valid and Ready,
p. 36, `readyDest`). Subtask of #1224 (#1200, #963).

Frozen in a Valid and Ready configuration with every internal robot on `SEC/3` (none in the
interior of `SED/3`), Move to Finish Line brings the internal robots to their finish lines on
`SEC/3`; interrupted robots return radially to `SEC/3`. This generalizes the #993 files
(`AsyncCirclePhaseFinishSafe`, `AsyncCirclePhaseFinishHome`), which start from `LinkAt`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.10, Move to Finish Line | `ready_sec3_reaches_finish` | PROVED (assuming collision freedom `hI`, as the stub states) |
| Lemma 5.3.10, invariant part | `rf_finish_run_safe` (`AsyncCirclePhaseFinishGeom`) | PROVED |
| Lemma 5.3.10, termination part | `rf_finish_run_home` (`AsyncCirclePhaseFinishGeom`) | PROVED |
| Proposition 4.1.22 used for Waiting | `fg_ready_finished_waiting` (`AsyncCirclePhaseFinishGeom`) | PROVED from `RulesOk.finish_analogous` |

Route. The #993 proof from a `LinkAt` start uses only four of its facts: frozen, `n` points,
Valid and Ready (`RfStart`; the Waiting and walker components of `LinkAt` are never used). So
`finish_run_safe` and `finish_run_home` hold verbatim from the start of this lemma. `t'` is the
first time at which every internal robot of `cfgAt r t` stands at its finish target `F'(F(x))` on
`SEC/3` (it exists by `finish_run_home`); the invariant gives the frozen swarm there, Valid and
Ready with the same disk, the external robots unmoved on `SEC`, the internal robots on `SEC/3`
(so none inside `SED/3`, the centre is not occupied) and each on its finish line
(`finishTarget = x`). If that configuration is Regular or Pre-regular we stop there; otherwise
it is Waiting by `fg_ready_finished_waiting` (the radial image of `E(S) ∪ F`, whose finish points are
analogous, `RulesOk.finish_analogous`; `μ` is angular). Only `RulesOk`, `CritOk` and `GenSpec`
are used; the hypotheses `hO`, `hNR`, `hNP`, `hNC` are not needed (the paper's Lemma 5.3.10 also
lets robots inside `SED/3` return radially).

The helpers of `AsyncCircleFrameClasses` and `AsyncCircleFrameTargets` (`fc_*`, `ft_*`) and the
angle helpers of `Shared/Helpers03` (`ucf_*`) are used directly (cleanup #4623; `AsyncCircleFrameTargets`
is imported directly). The helpers of `AsyncCircleFinishAngles`, `AsyncCircleFinishTransport`,
`AsyncCirclePhaseFinishSafe`, `AsyncCirclePhaseFinishHome` and `AsyncCircleCautiousEntry` are still
copied here as `private` declarations. Extra import: `AsyncPreRegularSED3`.

Cleanup #6424: the helper lemmas repeated in the finish-line files (`fr_*`, `fh_*`, `fa_*`, `fb_*` and the
run definitions `finGoal`, `FinHome`, `PendIn`, `FinishRunInvariant`) are stated once in
`AsyncCirclePhaseFinishGeom`, which this file imports; where this docstring speaks of private copies,
the copies are now those shared declarations.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.10 with its internal-robot count bound. The Ready procedure can start
before the internal robots reach SEC/3. It keeps the original exterior robots on SEC. -/
theorem ready_reaches_finish_card {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hRd : IsReady (cfgAt r t)) :
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t') ∨
      (IsValid (cfgAt r t') ∧ IsReady (cfgAt r t') ∧ IsWaiting (cfgAt r t') ∧
        ¬ IsCentral (cfgAt r t') ∧
        (∀ x ∈ intPts (cfgAt r t'), OnFinishLine Fs (cfgAt r t') x) ∧
        (intPts (cfgAt r t')).card ≤ (intPts (cfgAt r t)).card)) := by
  classical
  have hcard : (cfgAt r t).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ (hI t)]
  have hL : RfStart W r t := ⟨hz, hcard, hV, trivial, hRd, trivial⟩
  have hex : ∃ s, t ≤ s ∧ FinHome Fs r t s := by
    obtain ⟨s0, hs0t, hs0⟩ := rf_finish_run_home hn hR hC hT r h0 hI hF hG hL
    exact ⟨s0, hs0t, hs0⟩
  obtain ⟨t1, ht1t, hhome, hmin⟩ : ∃ t1, t ≤ t1 ∧ FinHome Fs r t t1 ∧
      ∀ u, t ≤ u → u < t1 → ¬ FinHome Fs r t u :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun u hu hus hH => Nat.find_min hex hus ⟨hu, hH⟩⟩
  obtain ⟨hcard1, hv1, hrd1, hc1, hr1, -, hext, hint, hfz⟩ :=
    rf_finish_run_safe hn hR hC hT r h0 hI hF hG hL ht1t hmin
  refine ⟨t1, ht1t, hfz hhome, ?_⟩
  by_cases hm : IsRegular (cfgAt r t1) ∨ IsPreRegular (cfgAt r t1)
  · rcases hm with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  right
  right
  have hρ : 0 < radius (cfgAt r t) := ft_radius_pos hV
  have hρ1 : 0 < radius (cfgAt r t1) := by rw [hr1]; exact hρ
  -- every robot of time `t1`: an external robot of time `t` is still on `SEC`; an internal one
  -- stands at its finish target on `SEC/3`
  have hrob : ∀ i, OnSEC (cfgAt r t1) (r.posAt t1 i) ∨
      (r.posAt t1 i ∈ intPts (cfgAt r t1) ∧ OnSEC3 (cfgAt r t1) (r.posAt t1 i) ∧
        r.posAt t1 i ≠ center (cfgAt r t1) ∧
        finishTarget Fs (cfgAt r t1) (r.posAt t1 i) = r.posAt t1 i) := by
    intro i
    rcases fr_partition (fr_mem r t i) with hi | hi
    · left
      have hp := (hext i hi).1
      have hon := (fc_ext_mem hi).2
      unfold OnSEC at hon ⊢
      rw [hp, hc1, hr1]
      exact hon
    · right
      obtain ⟨-, hne, hmem, hft, -⟩ := hint i hi
      have hh := hhome i hi
      have hg := rf_fh_goal hR r hL hi
      refine ⟨hmem, ?_, ?_, ?_⟩
      · unfold OnSEC3
        rw [hh, hc1, hr1]
        exact hg
      · rw [hc1]
        exact hne
      · rw [hft, hh]
  have hno : ∀ x ∈ cfgAt r t1, ¬ InInt3 (cfgAt r t1) x := by
    intro x hx hx3
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    unfold InInt3 at hx3
    rcases hrob i with h | ⟨-, h, -⟩
    · unfold OnSEC at h
      linarith
    · unfold OnSEC3 at h
      linarith
  have hfin : ∀ x ∈ intPts (cfgAt r t1), OnFinishLine Fs (cfgAt r t1) x := by
    intro x hx
    obtain ⟨hxS, hxN⟩ := fc_int_mem hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxS
    rcases hrob i with h | ⟨-, -, -, hfx⟩
    · exact (hxN h).elim
    have e : finishTarget Fs (cfgAt r t1) (r.posAt t1 i) - center (cfgAt r t1) =
        (radius (cfgAt r t1) / 3 / dist (Fs (cfgAt r t1) (r.posAt t1 i)) (center (cfgAt r t1))) •
          (Fs (cfgAt r t1) (r.posAt t1 i) - center (cfgAt r t1)) := by
      unfold finishTarget antiFoot
      rw [add_sub_cancel_left]
    rw [hfx] at e
    unfold OnFinishLine
    rw [e]
    exact SameRay.sameRay_nonneg_smul_left _
      (div_nonneg (div_nonneg hρ1.le (by norm_num)) dist_nonneg)
  have hnc : ¬ IsCentral (cfgAt r t1) := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (show center (cfgAt r t1) ∈ cfgAt r t1 from h)
    rcases hrob i with h' | ⟨-, -, hne, -⟩
    · unfold OnSEC at h'
      rw [hi, dist_self] at h'
      linarith
    · exact hne hi
  -- The original exterior points remain on SEC, so the interior count cannot grow.
  have hExt : extPts (cfgAt r t) ⊆ extPts (cfgAt r t1) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (fc_ext_mem hx).1
    have hpos := (hext i hx).1
    apply Finset.mem_filter.2
    refine ⟨?_, ?_⟩
    · rw [← hpos]
      exact fr_mem r t1 i
    · simpa only [OnSEC, hc1, hr1] using (fc_ext_mem hx).2
  have hpartition (s : ℕ) : (extPts (cfgAt r s)).card + (intPts (cfgAt r s)).card =
      (cfgAt r s).card := by
    unfold extPts intPts
    exact Finset.card_filter_add_card_filter_not (s := cfgAt r s) (OnSEC (cfgAt r s))
  have hle : (intPts (cfgAt r t1)).card ≤ (intPts (cfgAt r t)).card := by
    have hExtCard := Finset.card_le_card hExt
    have ht := hpartition t
    have ht1 := hpartition t1
    omega
  exact ⟨hv1, hrd1, fg_ready_finished_waiting hR hcard1 hv1 hrd1 hno hfin, hnc, hfin, hle⟩

/-- Lemma 5.3.10, Move to Finish Line: frozen at `t` in a Valid and Ready configuration (not
Regular, Pre-regular or Central) with no robot in the interior of `SED/3`, a fair collision-free run
freezes at some `t' ≥ t` either Regular or Pre-regular, or Valid, Ready and Waiting, not Central,
with every internal robot on its finish line. -/
theorem ready_sec3_reaches_finish {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hRd : IsReady (cfgAt r t)) (hNR : ¬ IsRegular (cfgAt r t))
    (hNP : ¬ IsPreRegular (cfgAt r t)) (hNC : ¬ IsCentral (cfgAt r t))
    (hO : ∀ x ∈ cfgAt r t, ¬ InInt3 (cfgAt r t) x) :
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t') ∨
      (IsValid (cfgAt r t') ∧ IsReady (cfgAt r t') ∧ IsWaiting (cfgAt r t') ∧
        ¬ IsCentral (cfgAt r t') ∧
        ∀ x ∈ intPts (cfgAt r t'), OnFinishLine Fs (cfgAt r t') x)) := by
  have _hunused := And.intro hNR (And.intro hNP (And.intro hNC hO))
  obtain ⟨u, htu, hzu, hout⟩ :=
    ready_reaches_finish_card hn hR hC hT r h0 hI hF hG hz hV hRd
  refine ⟨u, htu, hzu, ?_⟩
  rcases hout with hreg | hpre | ⟨hValid, hReady, hWaiting, hCentral, hFinish, -⟩
  · exact Or.inl hreg
  · exact Or.inr (Or.inl hpre)
  · exact Or.inr (Or.inr ⟨hValid, hReady, hWaiting, hCentral, hFinish⟩)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
