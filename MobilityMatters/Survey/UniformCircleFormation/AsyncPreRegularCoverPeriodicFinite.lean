module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicThree
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFour
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Uniform circle formation in ASYNC: radial completions of a cautious move (Thm 5.2.29)

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Lemmas 5.2.14, 5.2.23, 5.2.26, 5.2.28 and
Thm 5.2.29 pp. 44-53; §4.2.1 pp. 33-34. Subtask of #1110 (#1090 B).

`radialCompletions S M` collects the Pre-regular sets obtained from `S` by keeping the points
outside `M` fixed and moving each point of `M` along its own ray from the centre of `SED(S)` to a
distance in `[radius S / 3, radius S]` (the window of the cautious moves of §4.2.1 in both
directions). The definition is class-neutral (it is reused for other classes). The theorem
`periodic_completions_finite` is the finiteness that Thm 5.2.29 derives, for Periodic sets
(`ucfClass = 3`), from Lemmas 5.2.14, 5.2.23, 5.2.26 and 5.2.28 (at most one or two Pre-regular
completions when the other points stay fixed).

Proof (case split of Thm 5.2.29, p. 52). By `periodic_job_cases` (#1129) the moving class has
`0`, `n/k` or `2n/k` points (`k` the period); either fewer than half of the points move (with the
`n = 6` proviso), and `radial_completions_finite_of_small` (#1130: Obs. 5.2.13, Lemma 5.2.14, three
edge lines with fixed points fix the polygon) applies, or `k = 3` with `2n/3` movers
(`periodic_completions_finite_three`, #1131, Lemma 5.2.26), or `k = 4` with `n/2` movers
(`periodic_completions_finite_four`, #1132, Lemma 5.2.28). A cautious job excludes Half-disk sets
(`ucf_not_halfDisk_of_cautiousJob`, in `Shared/Helpers05`).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 radial window of a cautious move | `radialCompletions` | DEFINITION |
| Algorithm UCF (cautious jobs exclude Half-disk sets) | `ucf_not_halfDisk_of_cautiousJob` | PROVED (in `Shared/Helpers05`) |
| Thm 5.2.29 (Lemmas 5.2.14, 5.2.23, 5.2.26, 5.2.28) | `periodic_completions_finite` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The Pre-regular sets reachable from `S` when the points outside `M` stay fixed and each point
of `M` moves along its own ray from the centre of `SED(S)` to a distance in
`[radius S / 3, radius S]`. -/
def radialCompletions (S M : Finset P) : Set (Finset P) :=
  {T | IsPreRegular T ∧ ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧
    (∀ x ∈ S, x ∉ M → g x = x) ∧
    ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S}

/-- Thm 5.2.29 (Lemmas 5.2.14, 5.2.23, 5.2.26, 5.2.28, pp. 44-53): for a Periodic set that is not
Equiangular, Biangular or Double-biangular, the moving class of the selected cautious job has only
finitely many Pre-regular radial completions. -/
theorem periodic_completions_finite {S M : Finset P} {dir : Bool} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (radialCompletions S M).Finite := by
  rcases periodic_job_cases h5 hC h3 hjob with ⟨h2, h7⟩ | ⟨hp, hM⟩ | ⟨hp, hM⟩
  · exact radial_completions_finite_of_small (by omega) (ucf_not_halfDisk_of_cautiousJob hjob) h2 h7
  · exact periodic_completions_finite_three h5 hC h3 hjob hp hM
  · exact periodic_completions_finite_four h5 hC h3 hjob hp hM

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
