module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadialRun
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadialStill
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadialMover

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Co-radial phase ends (Lemma 5.3.5, termination)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.5 pp. 59-61 (procedure Co-radial p. 36).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61, termination of procedure Co-radial | `co_radial_ends` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.5, termination part: from a frozen Co-radial start that is not Central and not
Half-disk (`n > 4`), a fair collision-free run of Algorithm UCF reaches a configuration that is
not Co-radial. -/
theorem co_radial_ends {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t0 : ℕ} (hz : FrozenAt r t0)
    (hc : ¬ IsCentral (cfgAt r t0)) (hh : ¬ IsHalfDisk (cfgAt r t0))
    (hco : IsCoRadial (cfgAt r t0)) :
    ∃ t, t0 ≤ t ∧ ¬ IsCoRadial (cfgAt r t) := by
  classical
  by_contra hnever
  have hall (t : ℕ) (ht : t0 ≤ t) : IsCoRadial (cfgAt r t) := by
    by_cases heq : t = t0
    · simpa only [heq] using hco
    · by_contra hnot
      exact hnever ⟨t, ht, hnot⟩
  have hinv := fun t (ht : t0 ≤ t) =>
    coRadial_run_invariant hn hT r hI hz hc hh ht (fun s hs _ => hall s hs)
  obtain ⟨T, hT0, hstill⟩ := coRadial_eventually_still hn hT r hI hF hz hc hh hall hinv
  obtain ⟨-, -, -, hreg, hpre, hcentral, hhalf⟩ := hinv T hT0
  have hcard : 5 ≤ (cfgAt r T).card := by
    rw [cfgAt, Finset.card_image_of_injective _ (hI T)]
    simpa using hn
  obtain ⟨x, hx, hmove⟩ := coRadial_some_mover hcard (hall T hT0) hcentral hhalf
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨L, hTL, hev, hidle⟩ := pc_look_after r hF i T
  obtain ⟨-, -, D, hD, τ, hpend⟩ := pc_look hT r L i hidle hev
  have hpos : r.posAt L = r.posAt T := funext fun j => (hstill L hTL j).1
  have hcfg : cfgAt r L = cfgAt r T := by
    unfold cfgAt
    rw [hpos]
  rw [hcfg, hpos] at hD
  simp only [genDest, genStep, ite_eq_right hreg, ite_eq_right hpre,
    ite_eq_right hcentral, ite_eq_right hhalf, ite_eq_left (hall T hT0)] at hD
  have hstop := (hstill (L + 1) (by omega) i).2
  rw [hpend, hpos] at hstop
  rcases stopPoint_reaches_or_far (r.posAt T i) D τ 1 with hreach | hfar
  · rw [hreach] at hstop
    rw [hstop] at hD
    exact hmove hD
  · rw [hstop, dist_self] at hfar
    norm_num at hfar

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
