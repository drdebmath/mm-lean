module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSupportingUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm

@[expose] public section

/-!
# Shared marked-edge facts of a supporting polygon

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 p. 19 (supporting polygon, marked edges) | `dup_hsd_edge` | PROVED |

Every point of a marked supporting polygon of `T` (`|T| ≥ 6`) lies inside every marked edge line,
on some marked edge line, and on the segment of a marked edge whose line holds it. Shared by
`hsd_edge` and `bce_edge`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

noncomputable section

/-- Every point of a marked supporting polygon lies inside every marked edge line, on some
marked edge line, and on the segment of a marked edge whose line holds it. -/
theorem dup_hsd_edge {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (h6 : 6 ≤ T.card)
    (hT : IsMarkedSupporting T o ρ φ p) :
    (∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) ≤
        ρ * Real.cos (Real.pi / T.card)) ∧
    (∀ x ∈ T, ∃ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card)) ∧
    (∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card) →
      x ∈ segment ℝ (polyVertex o ρ φ T.card (2 * k + p))
        (polyVertex o ρ φ T.card (2 * k + p + 1))) := by
  have hρ : 0 < ρ := hT.1
  have h2 : 2 ∣ T.card := even_iff_two_dvd.mp hT.2.1
  have hn0 : 0 < T.card := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx k
    obtain ⟨a, ha⟩ := supUnique_cover h6 hT hx
    exact supUnique_sv_le o φ hn0 hρ (2 * k + p) (2 * a + p) ha
  · intro x hx
    obtain ⟨a, ha⟩ := supUnique_cover h6 hT hx
    exact ⟨a, supUnique_sv_eq o ρ φ T.card _ ha⟩
  · intro x hx k hk
    obtain ⟨a, ha⟩ := supUnique_cover h6 hT hx
    by_cases hm : (2 * a + p) % T.card = (2 * k + p) % T.card
    · have he := supUnique_edge_mod o ρ φ hn0 hm
      rw [he] at ha
      exact ha
    · have hlt := supUnique_sv_lt o φ (by omega) h2 hρ hm (by omega) ha
      linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
