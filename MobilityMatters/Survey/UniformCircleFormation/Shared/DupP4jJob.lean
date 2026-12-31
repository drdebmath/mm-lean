module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02

@[expose] public section

/-!
# Shared cautious-job helpers of the period-3 and period-4 Bi-periodic job files

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.29 p. 52, Obs. 4.1.19. One kept proof of the
two helpers that `AsyncPreRegularCoverPeriodicThreeJob` (`p3j_*`) and
`AsyncPreRegularCoverPeriodicFourJob` (`p4j_*`) both used. No survey row is stated here.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.29, the moving set of a cautious job | `dup_p4j_job` | PROVED |
| Thm 5.2.29, `selectC` for class 3 | `dup_p4j_sel` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The moving set of a cautious job: Move All to SEC, or the walkers when every internal point
is a walker. -/
theorem dup_p4j_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    M = selectC S ∨ (M = stdWalker S ∧ intPts S ⊆ stdWalker S) := by
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h <;> first
    | (cases h; done)
    | (cases h; exact Or.inl rfl)
    | (cases h; exact Or.inr ⟨rfl, by assumption⟩)

/-- For class 3, `selectC` is empty or a smallest analogy class with a point off SEC. -/
theorem dup_p4j_sel {S : Finset P} (h3 : ucfClass S = 3) :
    selectC S = ∅ ∨ ∃ w ∈ S, (∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) →
      (analogyClass S w).card ≤ (analogyClass S z).card) ∧ selectC S = analogyClass S w := by
  have hB : ¬ IsBiangular S := by intro h; unfold ucfClass at h3; split_ifs at h3; simp_all
  have hD : ¬ IsDoubleBiangular S := by
    intro h; unfold ucfClass at h3; split_ifs at h3; simp_all
  unfold selectC
  simp only [ite_eq_right hB, ite_eq_right hD]
  rcases pickClass_eq_empty_or_analogyClass S (fun C => (∃ y ∈ C, ¬ OnSEC S y) ∧
      ∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) → C.card ≤ (analogyClass S z).card) with
    h | ⟨w, hw, hQ, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, hw, hQ.2, he⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
