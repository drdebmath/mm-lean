module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThreeCore

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 Bi-periodic completions (Lemma 5.2.26)

Source: [Flocchini2017Uniform] (arXiv version), Obs. 5.2.25 and Lemma 5.2.26 pp. 50-51, Lemma 5.2.24 p. 50, Thm 5.2.29 p. 52. Subtask of #1120 (#1110, Thm 5.2.29).

Period 3 and a moving class of `2n/3` points: the other class (`n/3` points, Equiangular) is on `SEC`, the completions keep it fixed and keep the angle sequences around the centre, and Lemma 5.2.26 says no such set is Pre-regular. The set in the conclusion is, verbatim, the body of `radialCompletions S M` of AsyncPreRegularCoverPeriodicFinite.lean (#1120); it is spelled out because that file imports this one. 

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.26 (via Obs. 5.2.25, Lemma 5.2.24) | `periodic_completions_finite_three` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem periodic_completions_finite_three {S M : Finset P} {dir : Bool} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hp : period S = 3) (hM : 3 * M.card = 2 * S.card) :
    {T : Finset P | IsPreRegular T ∧ ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧
      (∀ x ∈ S, x ∉ M → g x = x) ∧
      ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
        radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S}.Finite := by
  obtain ⟨hMS, hF⟩ := pt3_job h5 hC h3 hjob hp hM
  refine Set.finite_empty.subset ?_
  rintro T ⟨hpre, g, hinj, hT, hfix, hray⟩
  obtain ⟨hcT, hrT, hCT, hα⟩ := pt3_sed h5 hC h3 hp hM hMS hF hinj hT hfix hray
  exact (pt3_core h5 hC h3 hp hM hMS hF hinj hT hfix hray hcT hrT hCT hα hpre).elim

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
