module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfLeaveResidual
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadialHandOff
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialExitSector
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: after Half-disk the swarm freezes (Lemma 5.3.6, p. 63)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Subtask of hub #1298
(parent piece `half_disk_freezes`, AsyncCirclePhaseHalfExit), within #1230.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 63, from t4 | `half_exit_freezes` | PROVED (Co-radial with radial legs: `radial_handoff_freezes`; non-Co-radial interior legs: `radial_interior_freezes_inner`; remaining lateral branches: `half_exit_lateral_freezes`, #2301) |
| Lemma 5.3.4 for legs inside `SED/3` (EarlyRadial, HalfLateral, HalfInner) | `radial_interior_freezes_inner` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.4 (`radial_interior_freezes`) for legs that start in the interior of `SED/3` and end
in `SED/3` (the `EarlyRadial`, `HalfLateral` and `HalfInner` legs of the Half-disk exit, coordinator
ruling of 18 Dec 2026). The proof is that of `radial_interior_freezes`, which uses no more of
`EarlyRadial` than these two facts. -/
theorem radial_interior_freezes_inner {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (_hR : RulesOk W Fs n) (_hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t0 : ℕ}
    (_hclass : ¬ IsRegular (cfgAt r t0) ∧ ¬ IsPreRegular (cfgAt r t0) ∧
      ¬ IsCentral (cfgAt r t0) ∧ ¬ IsHalfDisk (cfgAt r t0) ∧ ¬ IsCoRadial (cfgAt r t0))
    (htraj : ∀ i, pcPend r t0 i = r.posAt t0 i ∨
      (InInt3 (cfgAt r t0) (r.posAt t0 i) ∧ InSED3 (cfgAt r t0) (pcPend r t0 i)))
    (hclean : LegsClean (center (cfgAt r t0)) (r.posAt t0) (pcPend r t0)) :
    ∃ t, t0 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  obtain ⟨c, hc⟩ : ∃ c, center (cfgAt r t0) = c := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, radius (cfgAt r t0) = R := ⟨_, rfl⟩
  rw [hc] at hclean
  have hn0 : 0 < n := by omega
  have hne0 : (cfgAt r t0).Nonempty := ⟨_, rif_mem r t0 ⟨0, hn0⟩⟩
  have hR : 0 < R := by
    rw [← hRd]
    exact radius_pos (rif_mem r t0 ⟨0, hn0⟩) (rif_mem r t0 ⟨1, by omega⟩)
      (fun h => absurd (hI t0 h) (Fin.ne_of_val_ne (by norm_num)))
  have hinit : rifInv c R (r.posAt t0) (r.posAt t0) (pcPend r t0) := by
    refine ⟨hclean, fun i hi => ?_, fun i hi => ?_⟩
    · rcases htraj i with h | h
      · exact ⟨rfl, h⟩
      · have h2 := h.1
        unfold InInt3 at h2
        rw [hc, hRd] at h2
        exact absurd h2 (not_lt.2 hi)
    · refine ⟨hi.le, ?_, fun _ => hi⟩
      rcases htraj i with h | h
      · rw [h]; exact hi.le
      · have h2 := h.2
        unfold InSED3 at h2
        rw [hc, hRd] at h2
        exact h2
  have hexit : ∃ t, t0 ≤ t ∧ rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t) ∧
      ∀ k, R / 3 ≤ dist (r.posAt t k) c := by
    by_contra hno
    push Not at hno
    have H : ∀ t, t0 ≤ t → rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hinit
      | succ t ht ih => exact rif_step_geo ih (rif_run_step hn hT r hI hc hRd hR ih (hno t ht ih))
    choose T hTx using fun i =>
      rif_robot_exits hn hT r hI hF hc hRd hR H (fun t ht => hno t ht (H t ht)) i
    obtain ⟨k, hk⟩ := hno (t0 + ∑ i, T i) (by omega) (H _ (by omega))
    have hle : T k ≤ ∑ i, T i :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (T j)) (Finset.mem_univ k)
    have := hTx k (t0 + ∑ i, T i) (by omega)
    linarith
  obtain ⟨t, ht, hinv, hall⟩ := hexit
  refine ⟨t, ht, ?_, ?_⟩
  · rw [pc_frozen_iff]
    intro i
    by_cases hi : R / 3 ≤ dist (r.posAt t0 i) c
    · obtain ⟨h1, h2⟩ := hinv.2.1 i hi
      rw [h1, h2]
    · by_contra hne
      have := (hinv.2.2 i (lt_of_not_ge hi)).2.2 hne
      linarith [hall i]
  · obtain ⟨hcS, -⟩ := rif_inv_sed r hc hRd hne0 hR hinv
    have hcard : (cfgAt r t).card = n := rif_card r (hI t)
    obtain ⟨-, hh, hco⟩ :=
      rif_class (fun z hz => rif_cfg r t hz) (fun j => rif_mem r t j) hcS hinv.1
    right; right
    by_cases hv : IsValid (cfgAt r t)
    · left; exact hv
    · right; exact ⟨by omega, hco, hh, hv⟩

private theorem halfExit_nonCoRadial {n : ℕ} (hn : 5 ≤ n)
    {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t4 : ℕ} (hx : HalfExitAt r t4)
    (hco : ¬ IsCoRadial (cfgAt r t4))
    (hinside : ∀ i, pcPend r t4 i ≠ r.posAt t4 i → InInt3 (cfgAt r t4) (r.posAt t4 i)) :
    ∃ t, t4 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  classical
  have hclean := hx.2.2.2.1 hco
  have h5 : 5 ≤ (cfgAt r t4).card := by rw [rif_card r (hI t4)]; exact hn
  have htraj : ∀ i, pcPend r t4 i = r.posAt t4 i ∨
      (InInt3 (cfgAt r t4) (r.posAt t4 i) ∧ InSED3 (cfgAt r t4) (pcPend r t4 i)) := by
    intro i
    by_cases heq : pcPend r t4 i = r.posAt t4 i
    · exact Or.inl heq
    refine Or.inr ⟨hinside i heq, ?_⟩
    rcases (hx.2.2.1 i).resolve_left heq with hrad | ⟨hlat | hin, -⟩ | ⟨e, he, hei, -, hsr, -⟩
    · obtain ⟨-, hx3, q, hq, hd, -⟩ := hrad
      unfold InInt3 at hx3
      unfold OnSEC3 at hq
      exact rif_seg_le hx3.le (le_of_eq hq) hd
    · obtain ⟨hx3, ⟨q, hq, hd, -⟩, -⟩ := hlat
      unfold InSED3 at hx3
      unfold OnSEC3 at hq
      exact rif_seg_le hx3 (le_of_eq hq) hd
    · exact hin.2.1
    · exact absurd ⟨r.posAt t4 i, rif_mem r t4 i, e, he, Ne.symm hei, hsr⟩ hco
  by_cases hfin : IsRegular (cfgAt r t4) ∨ IsPreRegular (cfgAt r t4)
  · refine ⟨t4, le_rfl, (pc_frozen_iff r t4).2 ?_, hfin.elim Or.inl fun H => Or.inr (Or.inl H)⟩
    intro i
    by_contra hi
    have hpos := hinside i hi
    obtain hreg | hpre := hfin
    · have hsec := coRadial_regular_onSEC h5 hreg _ (rif_mem r t4 i)
      unfold OnSEC at hsec
      unfold InInt3 at hpos
      linarith [dist_nonneg (x := r.posAt t4 i) (y := center (cfgAt r t4))]
    · exact preRegular_not_inSED3 h5 hpre _ (rif_mem r t4 i) hpos.le
  · exact radial_interior_freezes_inner hn hR hC hT r hI hF
      ⟨(not_or.mp hfin).1, (not_or.mp hfin).2, hx.1, hx.2.1, hco⟩ htraj hclean

/-- Lemma 5.3.6 from `t4` (p. 63, last paragraph): Co-radial at `t4`, the lateral legs end and
Lemma 5.3.5 (`co_radial_freezes`) applies; otherwise Lemma 5.3.4 (`radial_interior_freezes`). -/
theorem half_exit_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t4 : ℕ}
    (hx : HalfExitAt r t4) :
    ∃ t, t4 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  classical
  by_cases hco : IsCoRadial (cfgAt r t4)
  · by_cases hrad : ∀ i, pcPend r t4 i = r.posAt t4 i ∨
        (EarlyRadial (cfgAt r t4) (r.posAt t4 i) (pcPend r t4 i) ∧
          SameRay ℝ (pcPend r t4 i - center (cfgAt r t4))
            (r.posAt t4 i - center (cfgAt r t4)))
    · exact radial_handoff_freezes hn hR hC hT r hI hF hx.1 hx.2.1 hrad
    · exact half_exit_lateral_freezes hn hR hC hT r hI hF hx (Or.inl ⟨hco, hrad⟩)
  · by_cases hin : ∀ i, pcPend r t4 i ≠ r.posAt t4 i → InInt3 (cfgAt r t4) (r.posAt t4 i)
    · exact halfExit_nonCoRadial hn hR hC hT r hI hF hx hco hin
    · exact half_exit_lateral_freezes hn hR hC hT r hI hF hx (Or.inr ⟨hco, hin⟩)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
