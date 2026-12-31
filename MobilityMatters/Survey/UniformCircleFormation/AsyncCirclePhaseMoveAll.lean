module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseWalkAll

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.3.9 (Move All to SEC)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.9 pp. 64-65. Subtask of #1200 (#963).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.9 (with the Biangular partial-move outcome the paper's proof omits, cf. `waiting_moves_all_foot`) | `waiting_moves_all` | PROVED (corollary of `waiting_moves_all_foot`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Lemma 5.3.9: frozen in a Valid and Waiting configuration (internal robots on their finish
lines if it is also Ready) in which some internal robot is not a walker, a fair collision-free
run freezes later either Regular or Pre-regular, or Valid and Waiting, not Central, with every
robot on `SEC`, or (restub 8 Dec 2026, the fourth outcome of `waiting_moves_all_foot`, #1268)
Valid and Ready, not Central, with an internal robot off its finish line. -/
theorem waiting_moves_all {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hz : FrozenAt r t)
    (hV : IsValid (cfgAt r t)) (hW : IsWaiting (cfgAt r t))
    (hFL : IsReady (cfgAt r t) → ∀ x ∈ intPts (cfgAt r t), OnFinishLine Fs (cfgAt r t) x)
    (hsub : ¬ intPts (cfgAt r t) ⊆ W (cfgAt r t))
    (hNR : ¬ IsRegular (cfgAt r t)) (hNP : ¬ IsPreRegular (cfgAt r t))
    (hNC : ¬ IsCentral (cfgAt r t)) :
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t') ∨
      (IsValid (cfgAt r t') ∧ IsWaiting (cfgAt r t') ∧ ¬ IsCentral (cfgAt r t') ∧
        ∀ x ∈ cfgAt r t', OnSEC (cfgAt r t') x) ∨
      (IsValid (cfgAt r t') ∧ IsReady (cfgAt r t') ∧ ¬ IsCentral (cfgAt r t') ∧
        (∃ x ∈ intPts (cfgAt r t'), ¬ OnFinishLine Fs (cfgAt r t') x) ∧
        (intPts (cfgAt r t')).card < (intPts (cfgAt r t)).card)) := by
  classical
  obtain ⟨u, htu, hzu, hout⟩ :=
    waiting_moves_all_foot hn hR hC hT r h0 hI hF hG hz hV hW hFL hsub hNR hNP hNC
  refine ⟨u, htu, hzu, ?_⟩
  rcases hout with hreg | hpre | ⟨hValid, hWaiting, hNotCentral, hSEC, -⟩ |
    ⟨hValid, hReady, hNotCentral, hoff, -, M, hM, hMne, -, hInt⟩
  · exact Or.inl hreg
  · exact Or.inr (Or.inl hpre)
  · exact Or.inr (Or.inr (Or.inl ⟨hValid, hWaiting, hNotCentral, hSEC⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨hValid, hReady, hNotCentral, hoff, ?_⟩))
    rw [hInt]
    obtain ⟨m, hm⟩ := hMne
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (fun x hx => (Finset.mem_sdiff.mp hx).1)).mpr
      ⟨m, hM hm, fun hx => (Finset.mem_sdiff.mp hx).2 hm⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

