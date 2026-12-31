module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseMatch
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseInvalid
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseEarly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseValid

@[expose] public section

/-!
# Uniform circle formation in ASYNC: from any start to the first frozen walker configuration

Source: [Flocchini2017Uniform] (arXiv version), §2 p. 5 (frozen), §5.3 Lemmas 5.3.1-5.3.9
pp. 57-66 and the first paragraph of the proof of Lemma 5.3.13 pp. 69-70 (the time `t_1`).
Subtask of #751 (part of #732, shared with #731).

`LinkAt W r t` is the property of the times `t_i` of the proof of Lemma 5.3.13 (p. 70): the swarm
is frozen in a Valid and Waiting and Ready configuration of `n` points in which the walkers lie on
`SEC/3` and all other robots on `SEC`.

Critical-point progress (restub of 24 Nov 2026): every cautious move of Lemmas 5.3.3-5.3.9 ends
through `cautious_move_completes` (#1182, Lemma 5.1.1 over runs, from the revised
`CritOk.finite_stops`). The run of ownscratch/lane3/T963Start.lean (midpoint critical points
refreshed after every Look) satisfied only the earlier interception-only `CritOk`; it violates
`finite_stops`, so it is no longer a counterexample. The statements below are unchanged.

| Source | Lean name | Status |
| --- | --- | --- |
| proof of Lemma 5.3.13 p. 70 (times `t_i`) | `LinkAt` | DEFINITION |
| Lemmas 5.3.1-5.3.2 pp. 57 | `goal_of_frozen_preRegular` | PROVED (from `frozen_matching_goal`, #1197) |
| Lemmas 5.3.3-5.3.10, first paragraph of the proof of Lemma 5.3.13 p. 70 | `phases_start` | PROVED (from `early_phases_freeze` #1199, `invalid_freezes` #1198, `valid_reaches_link` #1200, `frozen_matching_goal` #1197) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The times `t_i` of the proof of Lemma 5.3.13 (p. 70): frozen, Valid and Waiting and Ready, the
walkers on `SEC/3`, every other robot on `SEC`. -/
def LinkAt {n : ℕ} {tg : View .none → P} (W : WalkerRule)
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) : Prop :=
  FrozenAt r t ∧ (cfgAt r t).card = n ∧ IsValid (cfgAt r t) ∧ IsWaiting (cfgAt r t) ∧
    IsReady (cfgAt r t) ∧
    ∀ x ∈ cfgAt r t, (x ∈ W (cfgAt r t) → OnSEC3 (cfgAt r t) x) ∧
      (x ∉ W (cfgAt r t) → OnSEC (cfgAt r t) x)

/-- Lemmas 5.3.1 and 5.3.2: once the swarm of a fair run is frozen in a Regular or Pre-regular
configuration, the goal is reached (Regular, kept for ever). Fairness is needed: an idle-only run
from a Pre-regular hexagon never reaches the goal (counterexample posted on #963). -/
theorem goal_of_frozen_preRegular {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t : ℕ} (hz : FrozenAt r t)
    (hP : IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t)) :
    UniformCircleFormation.Goal r.posAt := by
  exact frozen_matching_goal hn hR hC hT r h0 hI hF hz hP

/-- Lemmas 5.3.3-5.3.10 with the first paragraph of the proof of Lemma 5.3.13: a fair
collision-free run that never reaches the goal reaches a time `t_1` (`LinkAt`). -/
theorem phases_start {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) :
    ∃ t, LinkAt W r t := by
  have hcard : ∀ t, (cfgAt r t).card = n := fun t => by
    rw [cfgAt, Finset.card_image_of_injective _ (hI t), Finset.card_univ, Fintype.card_fin]
  have hRP : ∀ t, FrozenAt r t → ¬ (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t)) :=
    fun t hz hP => hG (frozen_matching_goal hn hR hC hT r h0 hI hF hz hP)
  have hValid : ∀ t, FrozenAt r t → IsValid (cfgAt r t) → ¬ IsCentral (cfgAt r t) →
      ∃ t', LinkAt W r t' := by
    intro t hz hV hNC
    have hNR : ¬ IsRegular (cfgAt r t) := fun h => hRP t hz (Or.inl h)
    have hNP : ¬ IsPreRegular (cfgAt r t) := fun h => hRP t hz (Or.inr h)
    rcases valid_reaches_link hn hR hC hT r h0 hI hF hG hz hV hNR hNP hNC with
      ⟨t', -, hz', hP'⟩ | ⟨t', -, hL⟩
    · exact (hRP t' hz' hP').elim
    · exact ⟨t', hL⟩
  obtain ⟨t, hz, hP⟩ := early_phases_freeze hn hR hC hT r h0 hI hF hG
  rcases hP with hP | hP | ⟨hNC, hNH, hNCo⟩
  · exact (hRP t hz (Or.inl hP)).elim
  · exact (hRP t hz (Or.inr hP)).elim
  by_cases hV : IsValid (cfgAt r t)
  · exact hValid t hz hV hNC
  have hNR : ¬ IsRegular (cfgAt r t) := fun h => hRP t hz (Or.inl h)
  have hNP : ¬ IsPreRegular (cfgAt r t) := fun h => hRP t hz (Or.inr h)
  have hInv : IsInvalid (cfgAt r t) := ⟨by rw [hcard]; exact hn, hNCo, hNH, hV⟩
  obtain ⟨t', -, hz', hP'⟩ := invalid_freezes hn hR hC hT r h0 hI hF hG hz hInv hNR hNP hNC
  rcases hP' with hP' | hP' | ⟨hV', hNC'⟩
  · exact (hRP t' hz' (Or.inl hP')).elim
  · exact (hRP t' hz' (Or.inr hP')).elim
  · exact hValid t' hz' hV' hNC'

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
