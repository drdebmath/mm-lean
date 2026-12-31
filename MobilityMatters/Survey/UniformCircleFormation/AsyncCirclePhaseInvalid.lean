module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseInvalidInner
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseInvalidGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseInvalidEvent

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a frozen Invalid swarm freezes Pre-regular or Valid

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.3 pp. 57-59 (procedure Move All to SEC,
cautious moves of one analogy class at a time, Lemma 5.1.1). Subtask of #963.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.3 pp. 57-59 | `invalid_freezes` | PROVED (from `invalid_inner_finishes` #1331, `invalid_outward_entry`/`invalid_outward_geometry` #1332, `invalid_outward_event` #1333 and `cautious_move_completes` #1182, all done; build sorry-free) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.3: a fair collision-free run that never reaches the goal, frozen at `t` in an Invalid
(not Central, not Regular, not Pre-regular) configuration, freezes later in a Regular, Pre-regular
or Valid and not Central configuration. -/
theorem invalid_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hInv : IsInvalid (cfgAt r t)) (hNR : ¬ IsRegular (cfgAt r t))
    (hNP : ¬ IsPreRegular (cfgAt r t)) (hNC : ¬ IsCentral (cfgAt r t)) :
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t') ∨
      (IsValid (cfgAt r t') ∧ ¬ IsCentral (cfgAt r t'))) := by
  classical
  have _hR := hR
  have _h0 := h0
  have _hG := hG
  -- The phase contracts use global injectivity and prove progress even if the goal is reached.
  let success (v : ℕ) := IsRegular (cfgAt r v) ∨ IsPreRegular (cfgAt r v) ∨
    (IsValid (cfgAt r v) ∧ ¬ IsCentral (cfgAt r v))
  let invalidEntry (v : ℕ) := IsInvalid (cfgAt r v) ∧ ¬ IsRegular (cfgAt r v) ∧
    ¬ IsPreRegular (cfgAt r v) ∧ ¬ IsCentral (cfgAt r v) ∧
    ¬ ∃ x ∈ cfgAt r v, InInt3 (cfgAt r v) x
  have progress (u : ℕ) (hzu : FrozenAt r u) (hu : invalidEntry u) :
      ∃ v, u ≤ v ∧ FrozenAt r v ∧ (success v ∨
        (invalidEntry v ∧ (intPts (cfgAt r v)).card < (intPts (cfgAt r u)).card)) := by
    obtain ⟨hi, hnr, hnp, hnc, hinner⟩ := hu
    obtain ⟨movers, hjob, i, him, hiSEC⟩ :=
      invalid_outward_entry (W := W) (Fs := Fs) (r.posAt u) hi hnr hnp hnc hinner
    have hmem (j : Fin n) : r.posAt u j ∈ cfgAt r u :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hcard : 1 < (cfgAt r u).card := by
      have := hi.1
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
    have hr := radius_pos hx hy hxy
    have hb : ∀ x ∈ cfgAt r u, radius (cfgAt r u) / 3 ≤ dist x (center (cfgAt r u)) :=
      fun x hx => not_lt.mp (fun h => hinner ⟨x, hx, h⟩)
    let arrived (v : ℕ) := ∀ j ∈ movers, r.posAt v j = foot (cfgAt r u) (r.posAt u j)
    have hstart : ¬ arrived u := by
      intro h
      have hle := (isSED_center ⟨_, hmem i⟩).1 _ (hmem i)
      exact hiSEC (pc_end_fixed (S := cfgAt r u) (dir := true) (by
        simpa [pcEnd] using (h i him).symm) (hb _ (hmem i)) hle)
    by_contra hfail
    have hprefix (k : ℕ) :
        CautiousPrefix W Fs r u (u + k) true movers ∧ ¬ arrived (u + k) := by
      induction k with
      | zero =>
        refine ⟨⟨by omega, ?_⟩, by simpa using hstart⟩
        intro s hs hsu
        have heq : s = u := by omega
        subst s
        exact ⟨hjob, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
      | succ k ih =>
        obtain ⟨htrack, hfreeze, hann⟩ :=
          invalid_outward_event hC hT r hI hzu ih.1 hr hb
        obtain ⟨⟨hcenter, hradius, hfeet, hfixed, hnoncentral⟩, hend, hcontinue⟩ :=
          invalid_outward_geometry (W := W) (Fs := Fs) (r.posAt u) (r.posAt (u + k + 1))
            (hI u) (hI (u + k + 1)) movers hi hinner hjob ⟨i, him, hiSEC⟩ htrack
        have htime : u ≤ u + k + 1 := by omega
        have hnotEnd : ¬ arrived (u + k + 1) := by
          intro ha
          apply hfail
          refine ⟨u + k + 1, htime, hfreeze ha, ?_⟩
          rcases hend ha with hreg | hpre | hv | ⟨hi', hinner', hlt⟩
          · exact Or.inl (Or.inl hreg)
          · exact Or.inl (Or.inr (Or.inl hpre))
          · exact Or.inl (Or.inr (Or.inr ⟨hv, hnoncentral⟩))
          · by_cases hreg : IsRegular (cfgAt r (u + k + 1))
            · exact Or.inl (Or.inl hreg)
            by_cases hpre : IsPreRegular (cfgAt r (u + k + 1))
            · exact Or.inl (Or.inr (Or.inl hpre))
            exact Or.inr ⟨⟨hi', hreg, hpre, hnoncentral, hinner'⟩, hlt⟩
        have hnotPre : ¬ IsPreRegular (cfgAt r (u + k + 1)) := by
          intro hpre
          have hfrozen := hC.intercept hT r hzu ih.1 (fun v _ => hI v) hpre
          exact hfail ⟨u + k + 1, htime, hfrozen, Or.inl (Or.inr (Or.inl hpre))⟩
        rw [Nat.add_succ]
        refine ⟨⟨htime, ?_⟩, hnotEnd⟩
        intro s hs hsu
        by_cases hearly : s ≤ u + k
        · exact ih.1.2 s hs hearly
        have heq : s = u + k + 1 := by omega
        subst s
        exact ⟨hcontinue hnotPre (hann hnotEnd) hnotEnd, hcenter, hradius, hfeet, hfixed⟩
    have hpref : ∀ s, u ≤ s → CautiousPrefix W Fs r u s true movers := by
      intro s hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      exact (hprefix k).1
    obtain ⟨v, hv, ha⟩ := cautious_move_completes hC hT r hI hF hzu hpref
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
    exact (hprefix k).2 (by simpa using ha)
  have finish (k : ℕ) : ∀ u, (intPts (cfgAt r u)).card = k →
      FrozenAt r u → invalidEntry u → ∃ v, u ≤ v ∧ FrozenAt r v ∧ success v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hk hzu hu
      obtain ⟨v, huv, hzv, hs | ⟨hi, hlt⟩⟩ := progress u hzu hu
      · exact ⟨v, huv, hzv, hs⟩
      · rw [hk] at hlt
        obtain ⟨w, hvw, hzw, hs⟩ := ih _ hlt v rfl hzv hi
        exact ⟨w, huv.trans hvw, hzw, hs⟩
  obtain ⟨u, htu, hzu, hnc, hreg | hpre | hv | ⟨hi, hinner⟩⟩ :=
    invalid_inner_finishes hn hT r hI hF hz hInv hNR hNP hNC
  · exact ⟨u, htu, hzu, Or.inl hreg⟩
  · exact ⟨u, htu, hzu, Or.inr (Or.inl hpre)⟩
  · exact ⟨u, htu, hzu, Or.inr (Or.inr ⟨hv, hnc⟩)⟩
  · by_cases hreg : IsRegular (cfgAt r u)
    · exact ⟨u, htu, hzu, Or.inl hreg⟩
    by_cases hpre : IsPreRegular (cfgAt r u)
    · exact ⟨u, htu, hzu, Or.inr (Or.inl hpre)⟩
    obtain ⟨v, huv, hzv, hs⟩ := finish _ u rfl hzu ⟨hi, hreg, hpre, hnc, hinner⟩
    exact ⟨v, htu.trans huv, hzv, hs⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
