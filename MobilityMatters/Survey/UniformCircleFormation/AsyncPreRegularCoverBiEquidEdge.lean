module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHsdEdge

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Pre-regular sets: every point on a marked edge, all points inside

Source: [Flocchini2017Uniform] (arXiv version), §4.1 p. 19 and §5.2 p. 40 (supporting polygon,
marked edges). Subtask of #1288 (#1128, #1108).

For a marked supporting polygon `(o, ρ, φ, p)` of `T` (`|T| ≥ 6`), with `h = ρ cos(π/|T|)` the
apothem and `ν_k = polyEdgesNormal φ |T| (2k+p)` the normal of marked edge `k`: every point of `T`
lies on the inner side of every marked edge line, every point lies on some marked edge line, and a
point of `T` on the line of marked edge `k` lies on that edge's segment.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 19 supporting polygon | `bce_edge` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem bce_edge {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ} (h6 : 6 ≤ T.card)
    (hT : IsMarkedSupporting T o ρ φ p) :
    (∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) ≤
        ρ * Real.cos (Real.pi / T.card)) ∧
    (∀ x ∈ T, ∃ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card)) ∧
    (∀ x ∈ T, ∀ k : ℕ, inner ℝ (x - o) (polyEdgesNormal φ T.card (2 * k + p)) =
        ρ * Real.cos (Real.pi / T.card) →
      x ∈ segment ℝ (polyVertex o ρ φ T.card (2 * k + p))
        (polyVertex o ρ φ T.card (2 * k + p + 1))) :=
  dup_hsd_edge h6 hT

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
