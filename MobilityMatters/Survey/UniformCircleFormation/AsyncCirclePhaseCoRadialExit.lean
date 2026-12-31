module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialExitSector
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadialExitRun

@[expose] public section

/-!
# Uniform circle formation in ASYNC: leaving the Co-radial phase (Lemma 5.3.5, exit)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.5 pp. 59-61 (last paragraph: at the first
time `t3` the configuration is not Co-radial, it is not Central or Half-disk, the robots outside
`SED/3` are frozen and the hypotheses of Lemma 5.3.4 hold).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61, exit to Lemma 5.3.4 | `co_radial_exit` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.5, exit part: from a frozen Co-radial start that is not Central and not Half-disk
(`n > 4`), at the first time `t1 ≥ t0` at which the configuration is not Co-radial, the hypotheses
of `radial_interior_freezes` (Lemma 5.3.4) hold: the configuration is not Regular, Pre-regular,
Central, Half-disk or Co-radial, and every robot is frozen or on an `EarlyRadial` leg. -/
theorem co_radial_exit {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t0 : ℕ} (hz : FrozenAt r t0)
    (hc : ¬ IsCentral (cfgAt r t0)) (hh : ¬ IsHalfDisk (cfgAt r t0))
    (hco : IsCoRadial (cfgAt r t0)) {t1 : ℕ} (h01 : t0 ≤ t1)
    (hco1 : ∀ t, t0 ≤ t → t < t1 → IsCoRadial (cfgAt r t))
    (hnco : ¬ IsCoRadial (cfgAt r t1)) :
    (¬ IsRegular (cfgAt r t1) ∧ ¬ IsPreRegular (cfgAt r t1) ∧
      ¬ IsCentral (cfgAt r t1) ∧ ¬ IsHalfDisk (cfgAt r t1) ∧ ¬ IsCoRadial (cfgAt r t1)) ∧
    ∀ i, pcPend r t1 i = r.posAt t1 i ∨
      EarlyRadial (cfgAt r t1) (r.posAt t1 i) (pcPend r t1 i) := by
  obtain ⟨-, -, hnc, hnh, ⟨k, hk⟩, htraj⟩ :=
    coRadialExit_run hn hT r hI hz hc hh hco h01 hco1 hnco
  have hcard : 5 ≤ (cfgAt r t1).card := by
    rw [rif_card r (hI t1)]
    exact hn
  refine ⟨⟨?_, ?_, hnc, hnh, hnco⟩, ?_⟩
  · intro hreg
    have hon := coRadial_regular_onSEC hcard hreg _ (rif_mem r t1 k)
    have hR : 0 < radius (cfgAt r t1) :=
      radius_pos (rif_mem r t1 ⟨0, by omega⟩) (rif_mem r t1 ⟨1, by omega⟩)
        (fun h => absurd (hI t1 h) (Fin.ne_of_val_ne (by norm_num)))
    unfold OnSEC at hon
    unfold InSED3 at hk
    linarith
  · intro hpre
    exact preRegular_not_inSED3 hcard hpre _ (rif_mem r t1 k) hk
  · intro i
    rcases htraj i with h | ⟨hin, q, hq, hpq, hseg⟩
    · exact Or.inl h
    refine Or.inr ⟨(hseg _ (left_mem_segment ℝ _ _)).1, hin, q, hq, hpq, ?_⟩
    apply coRadialExit_sameSector_of_segment
    · exact fun a ha => (hseg a ha).1
    · intro z hz a ha
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_erase.mp hz
      obtain ⟨j, rfl⟩ := rif_cfg r t1 hz₂
      refine (hseg a ha).2 j ?_
      rintro rfl
      exact hz₁ rfl

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
