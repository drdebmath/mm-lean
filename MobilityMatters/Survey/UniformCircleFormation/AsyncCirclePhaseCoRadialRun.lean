module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialFresh
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialShrink

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Co-radial run invariant (Lemma 5.3.5, safety)

Source: [Flocchini2017Uniform] (arXiv version), procedure Co-radial p. 36, Lemma 5.3.5 pp. 59-61.
Subtask of hub #1290 (`co_radial_ends`).

While the run stays Co-radial from a frozen, not Central, not Half-disk start, the path invariant `CoRadialPathInvariant` holds for the pending segments `[posAt t i, pcPend r t i]` relative to the start, the disk is fixed, and the configuration is not Regular, Pre-regular, Central or Half-disk (so Algorithm UCF runs procedure Co-radial).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61 | `coRadial_run_invariant` | PROVED (Co-radial prefix invariant and fixed disk) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

theorem coRadial_run_invariant {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t0 : ℕ} (hz : FrozenAt r t0)
    (hc : ¬ IsCentral (cfgAt r t0)) (hh : ¬ IsHalfDisk (cfgAt r t0)) {t : ℕ} (ht : t0 ≤ t)
    (hco : ∀ s, t0 ≤ s → s ≤ t → IsCoRadial (cfgAt r s)) :
    CoRadialPathInvariant (cfgAt r t0) (r.posAt t0) (r.posAt t)
        (fun i => segment ℝ (r.posAt t i) (pcPend r t i)) ∧
      center (cfgAt r t) = center (cfgAt r t0) ∧ radius (cfgAt r t) = radius (cfgAt r t0) ∧
      ¬ IsRegular (cfgAt r t) ∧ ¬ IsPreRegular (cfgAt r t) ∧ ¬ IsCentral (cfgAt r t) ∧
      ¬ IsHalfDisk (cfgAt r t) := by
  classical
  let paths (s : ℕ) (i : Fin n) : Set P := segment ℝ (r.posAt s i) (pcPend r s i)
  have hmem (s : ℕ) (i : Fin n) : r.posAt s i ∈ cfgAt r s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hpath_mem (s : ℕ) (i : Fin n) : r.posAt s i ∈ paths s i :=
    left_mem_segment ℝ _ _
  have haway (i : Fin n) : r.posAt t0 i ≠ center (cfgAt r t0) := by
    intro hi
    apply hc
    change center (cfgAt r t0) ∈ cfgAt r t0
    rw [← hi]
    exact hmem t0 i
  let i₀ : Fin n := ⟨0, by omega⟩
  have hSED := isSED_center (show (cfgAt r t0).Nonempty from ⟨_, hmem t0 i₀⟩)
  have hR : 0 < radius (cfgAt r t0) :=
    (dist_pos.mpr (haway i₀)).trans_le (hSED.1 _ (hmem t0 i₀))

  have hclass (s : ℕ)
      (H : CoRadialPathInvariant (cfgAt r t0) (r.posAt t0) (r.posAt s) (paths s))
      (hsco : IsCoRadial (cfgAt r s)) :
      center (cfgAt r s) = center (cfgAt r t0) ∧
        radius (cfgAt r s) = radius (cfgAt r t0) ∧
        ¬ IsRegular (cfgAt r s) ∧ ¬ IsPreRegular (cfgAt r s) ∧
        ¬ IsCentral (cfgAt r s) ∧ ¬ IsHalfDisk (cfgAt r s) := by
    obtain ⟨hcenter, hradius, hhalf⟩ :
        center (cfgAt r s) = center (cfgAt r t0) ∧
          radius (cfgAt r s) = radius (cfgAt r t0) ∧ ¬ IsHalfDisk (cfgAt r s) :=
      coRadial_fixed_disk (x₀ := r.posAt t0) (x := r.posAt s) (p := paths s)
        hn hh haway (hpath_mem s) H
    have hcentral : ¬ IsCentral (cfgAt r s) := by
      intro hs
      change center (cfgAt r s) ∈ Finset.univ.image (r.posAt s) at hs
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hs
      exact H.away i _ (hpath_mem s i) (hi.trans hcenter)
    have hcard : (cfgAt r s).card = n := by
      simp [cfgAt, Finset.card_image_of_injective _ (hI s)]
    have hsize : 5 ≤ (cfgAt r s).card := by simpa only [hcard] using hn
    refine ⟨hcenter, hradius, ?_, ?_, hcentral, hhalf⟩
    · intro hreg
      obtain ⟨a, ha, b, hb, hab, hray⟩ := hsco
      have hdist (q : P) (hq : q ∈ cfgAt r s) :
          dist q (center (cfgAt r s)) = radius (cfgAt r s) :=
        coRadial_regular_onSEC hsize hreg q hq
      have hnorm : ‖a - center (cfgAt r s)‖ = ‖b - center (cfgAt r s)‖ := by
        simpa only [dist_eq_norm] using (hdist a ha).trans (hdist b hb).symm
      exact hab (sub_left_inj.mp (hray.eq_of_norm_eq hnorm))
    · intro hpre
      exact coRadial_preRegular_not_coRadial hsize hcentral hhalf hpre hsco

  have hbase : CoRadialPathInvariant (cfgAt r t0) (r.posAt t0) (r.posAt t0) (paths t0) := by
    have hsingle (i : Fin n) : paths t0 i = {r.posAt t0 i} := by
      change segment ℝ (r.posAt t0 i) (pcPend r t0 i) = _
      rw [(pc_frozen_iff r t0).mp hz i, segment_same]
    have hpoint (i : Fin n) (q : P) (hq : q ∈ paths t0 i) : q = r.posAt t0 i := by
      simpa only [hsingle i, Set.mem_singleton_iff] using hq
    have hray (i : Fin n) (q : P) (hq : q ∈ paths t0 i) :
        CoRadialRay (cfgAt r t0) (r.posAt t0 i) q := by
      simpa only [hpoint i q hq] using
        (SameRay.refl (r.posAt t0 i - center (cfgAt r t0)))
    refine
      { away := ?_
        bounds := ?_
        exterior := fun i _ => hsingle i
        anchors := fun i _ q hq => hray i q hq
        angle_bound := ?_
        overlap := fun i j _ q hq q' hq' _ => ⟨hray i q hq, hray j q' hq'⟩
        order := ?_
        root_endpoint := fun i q hq hnr => (hnr (hray i q hq)).elim
        turn_closest := fun i q hq hnr => (hnr (hray i q hq)).elim
        active := fun i => Or.inl (hsingle i) }
    · intro i q hq
      simpa only [hpoint i q hq] using haway i
    · intro i q hq
      simpa only [hpoint i q hq] using hSED.1 _ (hmem t0 i)
    · intro i q hq
      rw [hpoint i q hq, coRadial_theta_self _ (haway i)]
      exact div_nonneg (coRadial_minGap_nonneg _) (by norm_num)
    · intro i j _ hlt q hq _ q' hq' _
      simpa only [hpoint i q hq, hpoint j q' hq'] using hlt

  have hstep (s : ℕ)
      (H : CoRadialPathInvariant (cfgAt r t0) (r.posAt t0) (r.posAt s) (paths s))
      (hsco : IsCoRadial (cfgAt r s)) :
      CoRadialPathInvariant (cfgAt r t0) (r.posAt t0) (r.posAt (s + 1)) (paths (s + 1)) := by
    by_cases hlook : ∃ i : Fin n, r.ev s = .look i ∧ (r.state s).phase i = .idle
    · obtain ⟨i, hev, hid⟩ := hlook
      obtain ⟨hcenter, hradius, hreg, hpre, hcentral, hhalf⟩ := hclass s H hsco
      have hpos : r.posAt (s + 1) = r.posAt s := by
        have hs : r.state (s + 1) = ⟨(r.state s).conf, Function.update (r.state s).phase i
            (MobilityMatters.Assemble.PlaneEvents.Phase.looked (r.adv s) (r.state s).seen)⟩ := by
          show (r.state s).run _ _ (r.adv s) (r.ev s) = _
          rw [hev]
          simp only [MobilityMatters.Assemble.PlaneEvents.EState.run, hid]
        funext j
        change ((r.state (s + 1)).conf j).1.1 = ((r.state s).conf j).1.1
        rw [hs]
      have hsingle : paths s i = {r.posAt s i} := by
        have hpend : pcPend r s i = r.posAt s i := by
          change pcPendS (r.state s) i = ((r.state s).conf i).1.1
          simp only [pcPendS, hid]
          rfl
        change segment ℝ (r.posAt s i) (pcPend r s i) = _
        rw [hpend, segment_same]
      obtain ⟨-, -, D, hD, τ, hpend⟩ := pc_look hT r s i hid hev
      simp only [genDest, genStep, ite_eq_right hreg, ite_eq_right hpre,
        ite_eq_right hcentral, ite_eq_right hhalf, ite_eq_left hsco] at hD
      let A : Set P := segment ℝ (r.posAt s i) (pcPend r (s + 1) i)
      have hA : r.posAt s i ∈ A := left_mem_segment ℝ _ _
      have hsub : A ⊆ segment ℝ (r.posAt s i) D := by
        change segment ℝ (r.posAt s i) (pcPend r (s + 1) i) ⊆ _
        rw [hpend]
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
          (stopPoint_mem_segment _ _ _ _)
      have hpaths : paths (s + 1) = Function.update (paths s) i A := by
        funext j
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          change segment ℝ (r.posAt (s + 1) i) (pcPend r (s + 1) i) =
            segment ℝ (r.posAt s i) (pcPend r (s + 1) i)
          rw [hpos]
        · rw [Function.update_of_ne hji]
          have hother : ¬ (r.ev s = .look j ∧ (r.state s).phase j = .idle) := by
            intro hj
            apply hji
            have he := hev.symm.trans hj.1
            cases he
            rfl
          change segment ℝ (r.posAt (s + 1) j) (pcPend r (s + 1) j) =
            segment ℝ (r.posAt s j) (pcPend r s j)
          rw [hpos, (pc_other r s j hother).1]
      rw [hpaths, hpos]
      exact coRadial_fresh_invariant (x₀ := r.posAt t0) (x := r.posAt s) (p := paths s)
        H (hI t0) haway (hpath_mem s) hsco hcenter hradius hR i hsingle hA ⟨D, hD, hsub⟩
    · have hpending (i : Fin n) :=
        pc_other r s i (fun hi => hlook ⟨i, hi⟩)
      apply coRadial_shrink_invariant H (hI t0) (hpath_mem s) (hpath_mem (s + 1))
      · intro i
        obtain ⟨hp, hx⟩ := hpending i
        change segment ℝ (r.posAt (s + 1) i) (pcPend r (s + 1) i) ⊆
          segment ℝ (r.posAt s i) (pcPend r s i)
        rw [hp]
        exact (convex_segment _ _).segment_subset hx (right_mem_segment ℝ _ _)
      · intro i
        refine Or.inr ⟨pcPend r s i, rfl, ?_⟩
        change segment ℝ (r.posAt (s + 1) i) (pcPend r (s + 1) i) = _
        rw [(hpending i).1]

  have hprefix (k : ℕ) : t0 + k ≤ t →
      CoRadialPathInvariant (cfgAt r t0) (r.posAt t0) (r.posAt (t0 + k)) (paths (t0 + k)) := by
    induction k with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using hbase
    | succ k ih =>
      intro hk
      have hs : t0 + k ≤ t := by omega
      exact hstep (t0 + k) (ih hs) (hco (t0 + k) (by omega) hs)
  obtain ⟨k, htk⟩ := Nat.exists_eq_add_of_le ht
  have hfinal : CoRadialPathInvariant (cfgAt r t0) (r.posAt t0) (r.posAt t) (paths t) := by
    rw [htk]
    exact hprefix k (by omega)
  exact ⟨hfinal, hclass t hfinal (hco t ht le_rfl)⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

