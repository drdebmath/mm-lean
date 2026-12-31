module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseStart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinishGeom

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.3.10, the invariant of Move to Finish Line

Source: [Flocchini2017Uniform] (arXiv version), §5.3 Lemma 5.3.10 pp. 65-66, with Theorem 5.2.5
p. 42. Subtask of #993 (part of #973/#964/#751/#732, shared with #731).

From a time `t_i` (`LinkAt`) and as long as not every internal robot of `cfgAt r t` stands at its
finish target, the run keeps the invariant of the proof of Lemma 5.3.10: the external robots do
not move (so `SED` is fixed), the configuration stays Valid and Ready and is handled by Procedure
Valid and Ready (`readyDest`), every internal robot stays in `SED/3` and keeps its own finish
target, and its pending *Move* goes along the chord to that target or radially to `SEC/3`.

Pending paths remain ordered by their clockwise angles from a fixed external point. At a Look,
`ReachesFinish` excludes other robots' current rays from a new chord. The fixed order of the
finish targets separates the chord from already pending paths. Other events shrink paths.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.10 (invariant part), pp. 65-66 | `finish_run_safe` | PROVED (invariant through the first `FinHome` time, assuming collision freedom) |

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

/-- The invariant of Move to Finish Line (proof of Lemma 5.3.10): at every time `s ≥ t` before
the first time at which all internal robots stand at their finish targets (and at that time). -/
theorem finish_run_safe {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) {s : ℕ}
    (hts : t ≤ s) (hnh : ∀ u, t ≤ u → u < s → ¬ FinHome Fs r t u) :
    (cfgAt r s).card = n ∧ IsValid (cfgAt r s) ∧ IsReady (cfgAt r s) ∧
      center (cfgAt r s) = center (cfgAt r t) ∧ radius (cfgAt r s) = radius (cfgAt r t) ∧
      (∀ x, genStep W Fs Cr (cfgAt r s) x = readyDest W Fs Cr (cfgAt r s) x) ∧
      (∀ i, r.posAt t i ∈ extPts (cfgAt r t) →
        r.posAt s i = r.posAt t i ∧ PendIn r s i {r.posAt t i}) ∧
      (∀ i, r.posAt t i ∈ intPts (cfgAt r t) →
        InSED3 (cfgAt r t) (r.posAt s i) ∧ r.posAt s i ≠ center (cfgAt r t) ∧
        r.posAt s i ∈ intPts (cfgAt r s) ∧
        finishTarget Fs (cfgAt r s) (r.posAt s i) = finGoal Fs r t i ∧
        PendIn r s i (segment ℝ (r.posAt s i) (finGoal Fs r t i) ∪
          segment ℝ (r.posAt s i) (antiFoot (cfgAt r t) (r.posAt s i)))) ∧
      (FinHome Fs r t s → FrozenAt r s) := by
  -- The fixed interface includes assumptions used in the later progress argument.
  let _ := And.intro hC (And.intro h0 (And.intro hF hG))
  classical
  obtain ⟨hfreeze, hcard, hv, -, hrd, -⟩ := hL
  let S := cfgAt r t
  have hSn : S.Nonempty := Finset.card_pos.1 (by rw [hcard]; omega)
  obtain ⟨e, he⟩ := fr_ext_nonempty hSn
  have hρ := ft_radius_pos hv
  obtain ⟨hcorr, hsec⟩ := hR.finish_corr S hcard hv hrd
  have hboundary (i : Fin n) (hi : r.posAt t i ∈ intPts S) :
      OnSEC3 S (finGoal Fs r t i) ∧ finGoal Fs r t i ≠ center S ∧
      SameRay ℝ (Fs S (r.posAt t i) - center S) (finGoal Fs r t i - center S) :=
    fr_anti hρ (fc_sec_ne hρ (hsec _ hi))
  have hgoals (i : Fin n) (hi : r.posAt t i ∈ intPts S) :
      finGoal Fs r t i ≠ center S ∧ InSED3 S (finGoal Fs r t i) ∧
      SameSector (center S) (extPts S) (r.posAt t i) (finGoal Fs r t i) := by
    have hb := hboundary i hi
    exact ⟨hb.2.1, hb.1.le, fr_sector_same_angle he (hcorr.2 _ hi)
      (fb_cw_eq_of_sameRay hb.2.2 (fc_sec_ne hρ (hsec _ hi)) hb.2.1)⟩
  have hordered := fr_finish_order hR hcard hv hrd he
  have hbase : FinishRunInvariant S e (r.posAt t) (finGoal Fs r t) (r.posAt t) (fr_path r t) := by
    have hz := (fr_frozen_iff r t).1 hfreeze
    refine ⟨fun i _ => hz i, ?_, ?_, ?_⟩
    · intro i hi x hx
      have hxi : x = r.posAt t i := by simpa only [hz i, Set.mem_singleton_iff] using hx
      subst x
      obtain ⟨hiS, hiN⟩ := fc_int_mem hi
      have hgeom := hgoals i hi
      refine ⟨fc_int_ne hSn hv.2.1 hi, (hrd.1 _ hiS).resolve_left hiN, ?_⟩
      exact fb_sector_trans he (fa_comm.1 hgeom.2.2) (fa_comm.1 hgeom.2.2)
    · intro i hi
      left
      rw [hz i]
      exact Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
    · intro i j hij x hx y hy
      have hxi : x = r.posAt t i := by simpa only [hz i, Set.mem_singleton_iff] using hx
      have hyj : y = r.posAt t j := by simpa only [hz j, Set.mem_singleton_iff] using hy
      simpa only [hxi, hyj] using hij
  have hInv (u : ℕ) (htu : t ≤ u) (hus : u ≤ s) :
      FinishRunInvariant S e (r.posAt t) (finGoal Fs r t) (r.posAt u) (fr_path r u) := by
    induction u with
    | zero =>
      have h : t = 0 := by omega
      simpa only [← h] using hbase
    | succ u ih =>
      by_cases h : t = u + 1
      · simpa only [← h] using hbase
      · have htu' : t ≤ u := by omega
        have hus' : u < s := by omega
        exact fr_step hR hT r (hI t) (hI u) hv hrd he (ih htu' hus'.le) (hnh u htu' hus')
          hgoals (fun i j hij => hordered _ (fr_mem r t i) _ (fr_mem r t j) hij)
  have h := hInv s hts le_rfl
  obtain ⟨hc, hr, _, hv', hrd', hf⟩ := fr_transport hR r (hI t) (hI s) hv hrd he h
  have hext (i : Fin n) (hi : r.posAt t i ∈ extPts S) : r.posAt s i = r.posAt t i := by
    have hm := fr_pos_mem r s i
    simpa only [h.exterior i hi, Set.mem_singleton_iff] using hm
  have hend (i : Fin n) : fr_pending (r.state s) i ∈ fr_path r s i := right_mem_segment ℝ _ _
  refine ⟨fr_card r s (hI s), hv', hrd', hc, hr, fr_genStep hv' hrd' W Fs Cr, ?_, ?_, ?_⟩
  · intro i hi
    have hp : r.posAt s i ∈ ({r.posAt t i} : Set P) := hext i hi
    exact ⟨hext i hi, (fr_pending_iff r s i hp).2 (h.exterior i hi ▸ hend i)⟩
  · intro i hi
    have hp := h.interior i hi _ (fr_pos_mem r s i)
    have hs := hf i hi
    have hm : r.posAt s i ∈ segment ℝ (r.posAt s i) (finGoal Fs r t i) ∪
        segment ℝ (r.posAt s i) (antiFoot S (r.posAt s i)) :=
      Or.inl (left_mem_segment ℝ _ _)
    refine ⟨hp.2.1, hp.1, hs.1, hs.2, (fr_pending_iff r s i hm).2 ?_⟩
    rcases h.bounded i hi with hb | hb
    · exact Or.inl (hb (hend i))
    · exact Or.inr (hb (hend i))
  · intro hhome
    apply (fr_frozen_iff r s).2
    intro i
    rcases fr_partition (fr_mem r t i) with hi | hi
    · rw [h.exterior i hi, hext i hi]
    · have hfin := hhome i hi
      have hanti : antiFoot S (r.posAt s i) = r.posAt s i := by
        rw [hfin]
        exact fr_anti_self hρ (hboundary i hi).1
      apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (fr_pos_mem r s i))
      rcases h.bounded i hi with hb | hb
      · simpa only [← hfin, segment_same] using hb
      · simpa only [hanti, segment_same] using hb

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
