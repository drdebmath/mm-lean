module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiCrit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicCrit

@[expose] public section

/-!
# Uniform circle formation in ASYNC: critical sets for Double-biangular and Periodic configurations (§5.2)

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1, §5.1 and §5.2 Lemmas 5.2.20, 5.2.21, Thm 5.2.22 (Double-biangular) and Lemmas 5.2.23-5.2.28, Thm 5.2.29 (Periodic), pp. 46-53.
Subtask of #1068 (#750 part B). Contract: `ClassCover` of `AsyncPreRegularCoverDefs`.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.22 | `exists_classCover_doubleBiangular` | PROVED |
| Thm 5.2.29 | `exists_classCover_periodic` | PROVED |

Both reductions follow the Biangular pattern of `AsyncPreRegularCoverBi`: the class rule of each
subtask stays inside one finite set along a cautious move and covers the Pre-regular
configurations formed by it; the finite-stops obligation (Lemma 5.1.1) then follows from
`bi_finite_stops`. Axioms: propext, Classical.choice, Quot.sound (and `sorryAx` from the two
subtask stubs, and those imported through `AsyncPreRegularCoverBi`'s own stubs, until proved;
the reductions here use only `bi_finite_stops`, which has no `sorry`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Thm 5.2.22: Double-biangular sets (`ucfClass = 2`). -/
theorem exists_classCover_doubleBiangular : ∃ Ck : CritRule, ClassCover 2 Ck := by
  obtain ⟨Ck, hfr, hrun⟩ := exists_doubleBiangular_crit
  refine ⟨Ck, hfr, ?_⟩
  intro n hn Cr hCr
  refine ⟨?_, ?_⟩
  · intro tg hG r start dir movers hF hk
    exact bi_finite_stops hCr r hk (hrun n hn Cr hCr hG r hF hk).1
  · intro tg hG r start t dir movers hF hk hP hI hpre s h1 h2
    exact (hrun n hn Cr hCr hG r hF hk).2 hP hI hpre s h1 h2

/-- Thm 5.2.29: the other Periodic sets (`ucfClass = 3`). -/
theorem exists_classCover_periodic : ∃ Ck : CritRule, ClassCover 3 Ck := by
  obtain ⟨Ck, hfr, hrun⟩ := exists_periodic_crit
  refine ⟨Ck, hfr, ?_⟩
  intro n hn Cr hCr
  refine ⟨?_, ?_⟩
  · intro tg hG r start dir movers hF hk
    exact bi_finite_stops hCr r hk (hrun n hn Cr hCr hG r hF hk).1
  · intro tg hG r start t dir movers hF hk hP hI hpre s h1 h2
    exact (hrun n hn Cr hCr hG r hF hk).2 hP hI hpre s h1 h2

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
