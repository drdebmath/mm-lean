module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardAnchor

@[expose] public section

/-!
# Uniform circle formation in ASYNC, n = 6 companion continuum: the moving class has two points

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 and Lemma 5.2.31 pp. 54-55
(`A = {r0, r1}`); Lemma 5.2.14 (one mover: finitely many completions). Subtask of #1185 (G1).

Proof. `|M| ≤ 2` by `apf_select` / `apf_walker` (as in `sixNonCompanion_finite`); `|M| ≤ 1` gives
finitely many completions (`radial_completions_finite_of_small`, Lemma 5.2.14), contradicting
`hinf`; so `|M| = 2`. Axioms: propext, Classical.choice, Quot.sound.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31: with infinitely many radial completions the moving class is `{a, b}`, `a ≠ b` | `sixFamily_pair` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- n = 6, class 4, not Co-radial: if the selected cautious job has infinitely many radial
completions, the moving class has exactly two points. -/
theorem sixFamily_pair {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) :
    ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ M = {a, b} := by
  obtain ⟨hH, hMc⟩ := apf_job hjob
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hinjα := apf_alpha_inj h4 hSne
  have hM2 : M.card ≤ 2 := by
    rcases hMc with rfl | rfl
    · exact (apf_select hinjα h4).2
    · exact (apf_walker hSne hC hcen hinjα).2
  have hM2' : M.card = 2 := by
    by_contra hne
    have h1 : M.card ≤ 1 := by omega
    exact hinf (radial_completions_finite_of_small (by omega) hH (by omega) (Or.inr (Or.inl h1)))
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hM2'
  exact ⟨a, by simp, b, by simp, hab, rfl⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
