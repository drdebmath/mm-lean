module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourCore

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-4 Bi-periodic completions (Lemma 5.2.28)

Source: [Flocchini2017Uniform] (arXiv version), Obs. 5.2.27 and Lemma 5.2.28 pp. 51-52, Lemma 5.2.24 p. 50, Thm 5.2.29 p. 52. Subtask of #1120 (#1110, Thm 5.2.29).

Period 4, not Double-biangular, and a moving class of `n/2` points: the two classes of `n/4` points are on `SEC`, and Lemma 5.2.28 says no completion is Pre-regular. The set in the conclusion is, verbatim, the body of `radialCompletions S M` of AsyncPreRegularCoverPeriodicFinite.lean (#1120); it is spelled out because that file imports this one. 

Proof: the set is empty. `pt4_job` (#1146: `M ⊆ S`, every non-mover is on `SEC` in a class of
`n/4` points; Thm 5.2.29 cases k = 4, a = 1 Double-biangular excluded by `ucfClass S = 3`, and
Obs. 5.2.27; also `S` is Bi-periodic and `M` is one analogy class), `pt4_sed` (#1147: a
completion keeps `SED`, non-Co-radiality and the angle sequences) and `pt4_core` (#1148: Lemma
5.2.28 for the completion) give that no completion is Pre-regular. The subtask stubs were
restubbed on 24 Nov 2026 after #1147 proved the first `pt4_sed` stub false (a Uni-periodic set,
allowed by `ucfClass S = 3`, with the non-movers in a half-plane): `pt4_job` now also gives
`IsBiPeriodic S` and `∃ z ∈ S, M = analogyClass S z`, which `pt4_sed` and `pt4_core` assume.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.28 (via Obs. 5.2.27, Lemma 5.2.24) | `periodic_completions_finite_four` | PROVED (via `pt4_job`, `pt4_sed`, `pt4_core`, proved in subtasks #1146-#1148; standard axioms only) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem periodic_completions_finite_four {S M : Finset P} {dir : Bool} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hp : period S = 4) (hM : 2 * M.card = S.card) :
    {T : Finset P | IsPreRegular T ∧ ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧
      (∀ x ∈ S, x ∉ M → g x = x) ∧
      ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
        radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S}.Finite := by
  obtain ⟨hMS, hF, hB, hMc⟩ := pt4_job h5 hC h3 hjob hp hM
  refine Set.finite_empty.subset ?_
  rintro T ⟨hpre, g, hinj, hT, hfix, hray⟩
  obtain ⟨hcT, hrT, hCT, hα⟩ := pt4_sed h5 hC h3 hp hM hMS hF hB hMc hinj hT hfix hray
  exact (pt4_core h5 hC h3 hp hM hMS hF hB hMc hinj hT hfix hray hcT hrT hCT hα hpre).elim

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
