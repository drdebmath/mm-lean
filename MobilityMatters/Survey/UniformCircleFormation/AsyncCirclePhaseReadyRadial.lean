module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinishGeom

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.3.10, first step: the robots inside SED/3 move radially to SEC/3

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.10 pp. 65-66 (Procedure Valid and Ready,
p. 36, `readyDest`). Subtask of #1224 (#1200, #963).

Procedure Valid and Ready first sends the robots in the interior of `SED/3` radially to `SEC/3`
(`antiFoot`); the other robots stay. The run freezes once none is left inside, unless it froze
Regular or Pre-regular first.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.10, first branch of Valid and Ready | `ready_int3_clears` | PROVED (assuming collision freedom `hI`, as the stub states) |
| Lemma 5.3.10, invariant part | `rf_finish_run_safe` (`AsyncCirclePhaseFinishGeom`) | PROVED |
| Lemma 5.3.10, termination part | `rf_finish_run_home` (`AsyncCirclePhaseFinishGeom`) | PROVED |

Route. The event-run invariant and termination argument of the sibling task #1284
(`AsyncCirclePhaseReadyFinish`, itself a generalization of the #993 files) already cover a frozen
Valid and Ready start *with* robots in the interior of `SED/3`: the invariant lets such robots move
radially to `SEC/3` (first branch of `readyDest`) and the robots off their finish lines move to their
finish targets; that proof never uses its hypothesis that no robot is inside `SED/3`. Its helper
declarations are private, so they are copied here (with the same imports as #1284); the frame and
angle helpers (`fc_*`, `ft_*`, `ucf_*`) are used directly from `AsyncCircleFrameClasses`,
`AsyncCircleFrameTargets` and `Shared/Helpers03` (cleanup #4623).
`t'` is the first time at which every internal robot of `cfgAt r t` stands at its finish target on
`SEC/3`; the invariant gives a frozen swarm there, Valid and Ready, every robot on `SEC` or on
`SEC/3` (so none in the interior of `SED/3`, and the centre is unoccupied, so not Central). If that
configuration is Regular or Pre-regular we take the first two disjuncts; otherwise the third.
Only `RulesOk`, `CritOk` and `GenSpec` are used, with collision freedom `hI` as a hypothesis.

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

/-- Lemma 5.3.10, first step: frozen at `t` in a Valid and Ready configuration (not Regular,
Pre-regular or Central), a fair collision-free run freezes at some `t' ≥ t` either Regular or
Pre-regular, or Valid and Ready (not Regular, Pre-regular or Central) with no robot in the interior
of `SED/3`. -/
theorem ready_int3_clears {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hRd : IsReady (cfgAt r t)) (hNR : ¬ IsRegular (cfgAt r t))
    (hNP : ¬ IsPreRegular (cfgAt r t)) (hNC : ¬ IsCentral (cfgAt r t)) :
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t') ∨
      (IsValid (cfgAt r t') ∧ IsReady (cfgAt r t') ∧ ¬ IsRegular (cfgAt r t') ∧
        ¬ IsPreRegular (cfgAt r t') ∧ ¬ IsCentral (cfgAt r t') ∧
        ∀ x ∈ cfgAt r t', ¬ InInt3 (cfgAt r t') x)) := by
  classical
  have _hunused := And.intro hNR (And.intro hNP hNC)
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
  obtain ⟨_hcard1, hv1, hrd1, hc1, hr1, -, hext, hint, hfz⟩ :=
    rf_finish_run_safe hn hR hC hT r h0 hI hF hG hL ht1t hmin
  refine ⟨t1, ht1t, hfz hhome, ?_⟩
  by_cases hreg : IsRegular (cfgAt r t1)
  · exact Or.inl hreg
  by_cases hpre : IsPreRegular (cfgAt r t1)
  · exact Or.inr (Or.inl hpre)
  right
  right
  have hρ : 0 < radius (cfgAt r t) := ft_radius_pos hV
  have hρ1 : 0 < radius (cfgAt r t1) := by rw [hr1]; exact hρ
  -- every robot of time `t1`: an external robot of time `t` is still on `SEC`; an internal one
  -- stands at its finish target on `SEC/3`, off the centre
  have hrob : ∀ i, OnSEC (cfgAt r t1) (r.posAt t1 i) ∨
      (OnSEC3 (cfgAt r t1) (r.posAt t1 i) ∧ r.posAt t1 i ≠ center (cfgAt r t1)) := by
    intro i
    rcases fr_partition (fr_mem r t i) with hi | hi
    · left
      have hp := (hext i hi).1
      have hon := (fc_ext_mem hi).2
      unfold OnSEC at hon ⊢
      rw [hp, hc1, hr1]
      exact hon
    · right
      obtain ⟨-, hne, -, -, -⟩ := hint i hi
      have hh := hhome i hi
      have hg := rf_fh_goal hR r hL hi
      refine ⟨?_, ?_⟩
      · unfold OnSEC3
        rw [hh, hc1, hr1]
        exact hg
      · rw [hc1]
        exact hne
  have hno : ∀ x ∈ cfgAt r t1, ¬ InInt3 (cfgAt r t1) x := by
    intro x hx hx3
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    unfold InInt3 at hx3
    rcases hrob i with h | ⟨h, -⟩
    · unfold OnSEC at h
      linarith
    · unfold OnSEC3 at h
      linarith
  have hnc : ¬ IsCentral (cfgAt r t1) := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (show center (cfgAt r t1) ∈ cfgAt r t1 from h)
    rcases hrob i with h' | ⟨-, hne⟩
    · unfold OnSEC at h'
      rw [hi, dist_self] at h'
      linarith
    · exact hne hi
  exact ⟨hv1, hrd1, hreg, hpre, hnc, hno⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
