module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousSegments
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousJob

@[expose] public section

/-!
# Geometry of a cautious phase

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.2.1, pp. 33–34 | `cautious_job_boundary` | PROVED (via subtask #1027 `cautious_job_cases`, `selectC_subset`, now sorry-free) |
| Flocchini2017Uniform, Lemmas 5.3.3, 5.3.8–5.3.9 | `cautious_radial_geometry` | PROVED (via subtasks #1028 `cautious_radial_disk`, #1029 `cautious_radial_job`, now sorry-free) |

Import closure: 78 files (budget 60); fixed by the stub's imports, `AsyncCircleCautiousJob` alone has 77.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A selected cautious job has a moving set of robots and no point strictly inside SED/3. -/
theorem cautious_job_boundary {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) {S M : Finset P} {dir : Bool}
    (hcard : S.card = n) (hjob : cautiousJob W Fs S = some (dir, M)) :
    M ⊆ S ∧ 0 < radius S ∧ ∀ x ∈ S, radius S / 3 ≤ dist x (center S) := by
  obtain ⟨-, -, -, -, -, hno, hcase⟩ := cautious_job_cases hn hR hcard hjob
  have h2 : 1 < S.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  refine ⟨?_, radius_pos hx hy hxy, fun z hz => not_lt.mp (hno z hz)⟩
  rcases hcase with ⟨-, rfl, hV, hWt, -⟩ | ⟨-, rfl, -⟩
  · rw [hR.walker_foot S hcard hV hWt]
    exact Finset.filter_subset _ _
  · exact selectC_subset S

/-- Radial motion on the entry tracks fixes the disk and rays. Before the selected movers
reach their endpoints, a non-Ready successor that is not Pre-regular keeps the same job. -/
theorem cautious_radial_geometry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) (a b : Fin n → P) (dir : Bool) (movers : Finset (Fin n))
    (hai : Function.Injective a)
    (hjob : cautiousJob W Fs (Finset.univ.image a) = some (dir, movers.image a))
    (htrack : ∀ i, b i ∈ cautiousTrack (Finset.univ.image a) a dir movers i) :
    let I := Finset.univ.image a
    let S := Finset.univ.image b
    center S = center I ∧ radius S = radius I ∧
      (∀ i ∈ movers, foot S (b i) = foot I (a i) ∧ antiFoot S (b i) = antiFoot I (a i)) ∧
      (∀ i ∉ movers, b i = a i) ∧
      ¬ IsCentral S ∧ ¬ IsHalfDisk S ∧ ¬ IsCoRadial S ∧
      (∀ i j, i ≠ j → ¬ SameRay ℝ (b i - center S) (b j - center S)) ∧
      ((S = I ∨ ¬ IsReady S) → ¬ IsPreRegular S →
        (∃ i ∈ movers, b i ≠ cautiousEndpoint I dir (a i)) →
        cautiousJob W Fs S = some (dir, movers.image b)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩ :=
    cautious_radial_disk hn hR a b dir movers hai hjob htrack
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    cautious_radial_job hn hR a b dir movers hai hjob htrack⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
