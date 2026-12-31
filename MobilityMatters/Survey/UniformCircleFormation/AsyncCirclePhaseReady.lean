module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseReadyRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseReadyFinish

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.3.10 (internal robots reach their finish lines)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.10 pp. 65-66. Subtask of #1200 (#963).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.10, first step (robots inside `SED/3` to `SEC/3`) | `ready_int3_clears` (#1283) | PROVED (in `AsyncCirclePhaseReadyRadial`, #1283), assuming collision freedom |
| Lemma 5.3.10, Move to Finish Line | `ready_sec3_reaches_finish` (#1284) | PROVED (in `AsyncCirclePhaseReadyFinish`, #1284), assuming collision freedom |
| Lemma 5.3.10 | `ready_reaches_finish` | PROVED from the two subtask lemmas, assuming collision freedom (`hI`, as the brief requires) |

Route: `ready_int3_clears` brings the swarm to a frozen Valid and Ready configuration with no robot
in the interior of `SED/3` (or a frozen Regular or Pre-regular one); `ready_sec3_reaches_finish`
then runs Move to Finish Line from there.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.10: frozen in a Valid and Ready configuration (not Regular, Pre-regular or Central),
a fair collision-free run freezes later either Regular or Pre-regular, or in a Valid, Ready and
Waiting configuration, not Central, whose internal robots all lie on their finish lines. -/
theorem ready_reaches_finish {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hRd : IsReady (cfgAt r t)) (hNR : ¬ IsRegular (cfgAt r t))
    (hNP : ¬ IsPreRegular (cfgAt r t)) (hNC : ¬ IsCentral (cfgAt r t)) :
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t') ∨
      (IsValid (cfgAt r t') ∧ IsReady (cfgAt r t') ∧ IsWaiting (cfgAt r t') ∧
        ¬ IsCentral (cfgAt r t') ∧
        ∀ x ∈ intPts (cfgAt r t'), OnFinishLine Fs (cfgAt r t') x)) := by
  obtain ⟨t1, ht1, hz1, h1⟩ :=
    ready_int3_clears hn hR hC hT r h0 hI hF hG hz hV hRd hNR hNP hNC
  rcases h1 with h1 | h1 | ⟨hV1, hRd1, hNR1, hNP1, hNC1, hO1⟩
  · exact ⟨t1, ht1, hz1, Or.inl h1⟩
  · exact ⟨t1, ht1, hz1, Or.inr (Or.inl h1)⟩
  · obtain ⟨t2, ht2, h2⟩ :=
      ready_sec3_reaches_finish hn hR hC hT r h0 hI hF hG hz1 hV1 hRd1 hNR1 hNP1 hNC1 hO1
    exact ⟨t2, ht1.trans ht2, h2⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
