module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingAlmost
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Compose

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost] over the knows-`k` engine: the algorithm and its bounds

Subtask of hub task #717. The two survey rows of Theorem 5
(`obligation_Shibata2022Almost_dynamic_ring_almost_1` and `_1_moves` at
`model_dynamic_ring_almost_knows_k`) are proved in
`Survey/UniformDeploymentGraphs/Rows/DynamicRingAlmost.lean` from `theorem5_solver` alone.

`theorem5_solver`: one knows-`k` algorithm (`KAlgorithm`: states in `ℕ`, init/halted/step read
`k`, never `n`) and one constant `C` such that on every well-formed instance with `k ≥ 4`
(Theorem 5, "when k ≥ 4") under the variant's axes (synchronous, undirected, 1-interval
connected ring, almost uniform goal) the algorithm solves the instance, finitely many states
occur and at most `2 ^ (C k log₂ n + C)` (memory `O(k log n)` bits), every run is done after
`C n² + C` rounds, and every run makes at most `C n² + C` edge traversals.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4, Algorithms 3-6, Lemma 3, Theorem 5 (pp. 12-15) | `theorem5_solver` | PROVED (from `KnowsKT5Learner.learner_exists` and `KnowsKT5Compose.compose_solver`; an adapted protocol with the paper's bounds, see `KnowsKT5Gathered`) |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKTheorem5

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Models

/-- **Theorem 5 of [Shibata2022Almost]** (§4, p. 15) over the knows-`k` engine. -/
theorem theorem5_solver :
    ∃ alg : KAlgorithm, ∃ C : ℕ, ∀ w : UInstance, InstanceOk w → 4 ≤ w.k →
      USolvesN axes_dynamic_ring_almost alg w ∧
      OccursFinite axes_dynamic_ring_almost alg w ∧
      usedStatesN axes_dynamic_ring_almost alg w ≤ 2 ^ (C * (w.k * Nat.log2 w.n) + C) ∧
      TimeBoundN axes_dynamic_ring_almost alg w (C * w.n ^ 2 + C) ∧
      MoveBoundN axes_dynamic_ring_almost alg w (C * w.n ^ 2 + C) := by
  obtain ⟨L, C, hL⟩ := KnowsKT5Learner.learner_exists
  obtain ⟨C', h⟩ := KnowsKT5Compose.compose_solver L C hL
  exact ⟨KnowsKT5Compose.comp L, C', h⟩

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKTheorem5
