module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFixed
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggard

@[expose] public section

/-!
# Uniform circle formation in ASYNC: finite envelope of `sixRule` (Lemma 5.2.31)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1123 (n = 6 Aperiodic critical rule, companion continuum).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 / Cor 5.1.5 finitely many critical points | `sixRule_envelope` | PROVED (from subtasks #1136 `sixRule_fixed_envelope`, #1137 `sixLaggard_envelope`, both proved) |

`sixRule S` is empty unless the selected cautious job has infinitely many completions; then it is
the union of the still points, the non-companion completions and the chain points (one finite
set along the move, #1136) and the laggard completions (one finite set along the move, #1137).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Lemma 5.2.31 envelope: along every cautious prefix from a frozen class-4 start, the values of
`sixRule` lie in one finite set. -/
theorem sixRule_envelope {n : ℕ} (hn : 5 < n) {Cr : CritRule}
    (hCr : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S)
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (h4 : ucfClass (cfgAt r start) = 4) :
    ∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
      (∀ s ≤ t, Function.Injective (r.posAt s)) → sixRule (cfgAt r t) ⊆ B := by
  obtain ⟨B1, h1⟩ := sixRule_fixed_envelope r start dir movers
  obtain ⟨B2, h2⟩ := sixLaggard_envelope hn hCr hG r hF h4
  refine ⟨B1 ∪ B2, fun {t} hP hI => ?_⟩
  obtain ⟨hjob, -⟩ := hP.2 t hP.1 le_rfl
  have hfix := h1 hP hI
  unfold sixRule
  rw [hjob]
  dsimp only
  split_ifs with hfin
  · exact Finset.empty_subset _
  · have hlag := h2 hP hI hfin
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl (hfix (by simp [Finset.mem_union, hx]))
    · exact Or.inl (hfix (by simp [Finset.mem_union, hx]))
    · exact Or.inr (hlag hx)
    · exact Or.inl (hfix (by simp [Finset.mem_union, hx]))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
