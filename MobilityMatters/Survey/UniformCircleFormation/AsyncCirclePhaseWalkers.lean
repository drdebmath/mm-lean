module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkersSet
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseWalkWalkers

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.3.8 (Move Walkers to SEC/3)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.8 pp. 63-64 and the first paragraph of the proof of Lemma 5.3.13 p. 70. Subtask of #1200 (#963).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.8 | `waiting_moves_walkers` | PROVED (CONDITIONAL: `RulesOk` and `CritOk`; from `waiting_moves_walkers_foot`, #1269) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.8: frozen in a Valid and Waiting configuration (internal robots on their finish
lines if it is also Ready) whose internal robots are all walkers, with some walker, a fair
collision-free run freezes later either Regular or Pre-regular, or at a time `t_1`: Valid,
Waiting and Ready, the walkers on `SEC/3` and every other robot on `SEC`. -/
theorem waiting_moves_walkers {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hW : IsWaiting (cfgAt r t))
    (hFL : IsReady (cfgAt r t) → ∀ x ∈ intPts (cfgAt r t), OnFinishLine Fs (cfgAt r t) x)
    (hsub : intPts (cfgAt r t) ⊆ W (cfgAt r t)) (hne : (W (cfgAt r t)).Nonempty)
    (hNR : ¬ IsRegular (cfgAt r t)) (hNP : ¬ IsPreRegular (cfgAt r t))
    (hNC : ¬ IsCentral (cfgAt r t)) :
    (∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t'))) ∨
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (cfgAt r t').card = n ∧ IsValid (cfgAt r t') ∧
      IsWaiting (cfgAt r t') ∧ IsReady (cfgAt r t') ∧
      ∀ x ∈ cfgAt r t', (x ∈ W (cfgAt r t') → OnSEC3 (cfgAt r t') x) ∧
        (x ∉ W (cfgAt r t') → OnSEC (cfgAt r t') x) := by
  rcases waiting_moves_walkers_foot hn hR hC hT r h0 hI hF hG hz hV hW hFL hsub hne hNR hNP
    hNC with h | ⟨t', ht, hz', hc, hV', hW', hR', hpos, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨t', ht, hz', hc, hV', hW', hR', hpos⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
