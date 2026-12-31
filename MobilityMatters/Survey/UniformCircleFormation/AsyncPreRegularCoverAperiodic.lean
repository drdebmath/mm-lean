module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodicCrit

@[expose] public section

/-!
# Uniform circle formation in ASYNC: critical sets for Aperiodic configurations (§5.2)

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1, §5.1 and §5.2 Lemmas 5.2.14, 5.2.23, 5.2.30, 5.2.31 (n = 6) and Thm 5.2.32, pp. 53-56.
Subtask of #1068 (#750 part B). Contract: `ClassCover` of `AsyncPreRegularCoverDefs`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31, Thm 5.2.32 | `exists_classCover_aperiodic` | PROVED (from `exists_aperiodic_crit`, subtask #1111, proved and sorry-free) |

The reduction follows the Biangular pattern of `AsyncPreRegularCoverBi`: the class rule of the
subtask stays inside one finite set along a cautious move (finite stops by `bi_finite_stops`) and
covers the Pre-regular configurations formed by the move.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Lemma 5.2.31 and Thm 5.2.32: the remaining sets (`ucfClass = 4`; Aperiodic when not
Co-radial). -/
theorem exists_classCover_aperiodic : ∃ Ck : CritRule, ClassCover 4 Ck := by
  obtain ⟨Ck, hfr, hrun⟩ := exists_aperiodic_crit
  refine ⟨Ck, hfr, ?_⟩
  intro n hn Cr hCr
  refine ⟨?_, ?_⟩
  · intro tg hG r start dir movers hF hk
    exact bi_finite_stops hCr r hk (hrun n hn Cr hCr hG r hF hk).1
  · intro tg hG r start t dir movers hF hk hP hI hpre s h1 h2
    exact (hrun n hn Cr hCr hG r hF hk).2 hP hI hpre s h1 h2

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
