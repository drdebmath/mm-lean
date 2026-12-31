module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixEnvelope
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCover

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the n = 6 Aperiodic critical rule (Lemma 5.2.31)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
Lemmas 5.2.7, 5.2.14, 5.2.23, Obs 5.2.13, §4.2.1 pp. 33-34, §5.1 pp. 37-40. Subtask of #1111.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 (companion continuum, Lemma 5.2.30) | `exists_aperiodic_six_crit` | PROVED (via #1133 `sixRule_frame`, #1134 `sixRule_envelope`, #1135 `sixRule_cover`) |

`C6 := sixRule` (AsyncPreRegularCoverSixRule, #1133): equivariance `sixRule_frame` (#1133), envelope
`sixRule_envelope` (#1134), cover `sixRule_cover` (#1135).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Lemma 5.2.31: an extra critical rule `C6`, equivariant on class-4 sets, with a finite envelope
along every cautious move from a frozen class-4 start, which covers every Pre-regular
configuration formed when n = 6 and the moving class has infinitely many Pre-regular radial
completions (the companion continuum of Lemma 5.2.30). -/
theorem exists_aperiodic_six_crit : ∃ C6 : CritRule,
    (∀ (F : Frame) (S : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      C6 (S.image F.toLocal) = (C6 S).image F.toLocal) ∧
    ∀ n, 5 < n → ∀ Cr : CritRule,
      (∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
        cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
        Cr S = crHalf S ∪ C6 S) →
      ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
      ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ} {dir : Bool}
        {movers : Finset (Fin n)}, FrozenAt r start → ucfClass (cfgAt r start) = 4 →
        (∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t, Function.Injective (r.posAt s)) → C6 (cfgAt r t) ⊆ B) ∧
        (n = 6 → ¬ (radialCompletions (cfgAt r start) (movers.image (r.posAt start))).Finite →
          ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
          IsPreRegular (cfgAt r (t + 1)) →
          ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s)) := by
  refine ⟨sixRule, fun F S hC h4 => sixRule_frame F S hC h4, ?_⟩
  intro n hn Cr hCr tg hG r start dir movers hF h4
  refine ⟨sixRule_envelope hn hCr hG r hF h4, ?_⟩
  intro h6 hinf t hP hI hR s h1 h2
  subst h6
  exact sixRule_cover hCr hG r hF h4 hinf hP hI hR s h1 h2

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
