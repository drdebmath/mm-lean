module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortApproach
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortTransfer
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortHandoff

@[expose] public section

/-!
# Uniform circle formation in ASYNC: collinear Half-disk with a short principal ray (Lemma 5.3.6, p. 62)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Subtask of hub #1230.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 62, times t1-t2 | `half_disk_short_ray` | PROVED (from the helper modules #1378-#1384 and their subtasks) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.6, collinear case with a principal ray holding fewer than three robots (p. 62,
first two paragraphs). Either the run freezes in a final class, or it reaches a time `t2` that is
not Central, is Half-disk, is not in `HalfCaseA` for any principal direction, and every robot is
frozen or on an `EarlyRadial` leg. -/
theorem half_disk_short_ray {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t1 : ℕ}
    (hc : ¬ IsCentral (cfgAt r t1))
    (hA : ∃ v, IsPrincipalDir (cfgAt r t1) v ∧ HalfCaseA (cfgAt r t1) v)
    (htraj : ∀ i, pcPend r t1 i = r.posAt t1 i ∨
      (EarlyRadial (cfgAt r t1) (r.posAt t1 i) (pcPend r t1 i) ∧
        SameRay ℝ (pcPend r t1 i - center (cfgAt r t1)) (r.posAt t1 i - center (cfgAt r t1)))) :
    (∃ t, t1 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t))) ∨
    ∃ t2, t1 ≤ t2 ∧ ¬ IsCentral (cfgAt r t2) ∧ IsHalfDisk (cfgAt r t2) ∧
      (¬ ∃ v, IsPrincipalDir (cfgAt r t2) v ∧ HalfCaseA (cfgAt r t2) v) ∧
      ∀ i, pcPend r t2 i = r.posAt t2 i ∨
        EarlyRadial (cfgAt r t2) (r.posAt t2 i) (pcPend r t2 i) := by
  clear hR hC
  obtain ⟨hz, v, k, hline⟩ := halfShort_initial hn r (hI t1) hc hA htraj
  have fromTwo (t : ℕ) (ht : t1 ≤ t) (hf : FrozenAt r t)
      (hl : HalfShortLine (cfgAt r t) v 2) :
      ∃ t2, t1 ≤ t2 ∧ ¬ IsCentral (cfgAt r t2) ∧ IsHalfDisk (cfgAt r t2) ∧
        (¬ ∃ w, IsPrincipalDir (cfgAt r t2) w ∧ HalfCaseA (cfgAt r t2) w) ∧
        ∀ j, pcPend r t2 j = r.posAt t2 j ∨
          EarlyRadial (cfgAt r t2) (r.posAt t2 j) (pcPend r t2 j) := by
    obtain ⟨u, hu, i, q, hturn⟩ := halfShort_first_turn hn hT r hI hF hf hl
    obtain ⟨depart, hud, -, t2, hd2, -, -, hcen, hhalf, hnA, hlegs⟩ :=
      halfShort_handoff hn hT r hI hF hturn
    exact ⟨t2, ht.trans (hu.trans (hud.le.trans hd2)), hcen, hhalf, hnA, hlegs⟩
  right
  rcases hline.short_size with rfl | rfl
  · obtain ⟨u, hu, i, q, hturn⟩ := halfShort_first_turn hn hT r hI hF hz hline
    obtain ⟨t, ht, hf, hl⟩ := halfShort_transfer hn hT r hI hF hturn
    exact fromTwo t (hu.trans ht) hf hl
  · exact fromTwo t1 le_rfl hz hline

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
