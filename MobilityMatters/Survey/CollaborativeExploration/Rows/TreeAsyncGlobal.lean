module

public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeAsyncGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Rows.TreeAsyncGlobal.Polylog
public import MobilityMatters.Survey.CollaborativeExploration.Rows.TreeAsyncGlobalLower

@[expose] public section

/-!
# Asynchronous tree exploration with global communication: a regret of `log² k` is optimal

Row `obligation_optimal_time_tree_async_global` of the variant `tree_async_global` of the family
`collaborative-exploration` (hub task #405; audit: hub task #182). The survey calls the measure `time` tight: the
regret `O(log² k)` of [Cosson2026Polylog] matches the lower bound `Ω(log² k)` of [Cosson2025Asynchronous]. The row is
the conjunction of the two bounds, at the same model and the same measures
(`measuresAt axes_tree_async_global (by decide) true`). Both halves are proved in their own files; this file joins them.

| source | Lean name | status |
|---|---|---|
| [Cosson2026Polylog] Theorem 1.1, p. 2: `2 n + O(k D log² k)` moves | `Rows.Polylog.obligation_Cosson2026Polylog_tree_async_global_2_at_model` (hub task #6302) | PROVED there |
| [Cosson2025Asynchronous] Theorem 3.2: `c(k) (n + k D)` moves need `c(k) = Ω(log² k)` | `RowsTreeAsyncGlobalLower.obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model` (hub tasks #1180, #7528) | PROVED there, no hypothesis |
| both, the survey's optimality of `time` | `obligation_optimal_time_tree_async_global_at_model` | PROVED |

**Declared deviations** (audit #182, and the files of the two halves).
(1) The moves are the activations, a stay included, until every node is occupied once (`TeamExploresBy`). The sources
end later, when a robot at each node was activated.
(2) The schedules are fair and activate at most one robot in each round, as in the sources, where the adversary picks
one robot in each round; fairness restricts the adversary.
(3) The program is given a bound on the degree, and its view has the arrival port; the sources do not give these.
(4) [Cosson2026Polylog] assumes `k ≥ 2`; the row includes `k = 1`.
(5) The lower half (`MoveRegretLower`) speaks of arbitrarily large teams, not of every `k`.
Both sources are preprints. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RowsTreeAsyncGlobal

/-- **Row `obligation_optimal_time_tree_async_global`**: in the model `tree_async_global` a team of `k` robots explores
every tree with `n` nodes and depth `D` in `2 n + O(k D log² k)` moves ([Cosson2026Polylog] Theorem 1.1), and every
algorithm that explores every admitted tree has a move regret of `Ω(log² k)`, on arbitrarily large teams
([Cosson2025Asynchronous] Theorem 3.2). -/
theorem obligation_optimal_time_tree_async_global_at_model :
    Claims.collaborative_exploration.obligation_optimal_time_tree_async_global_at_model :=
  ⟨Rows.Polylog.obligation_Cosson2026Polylog_tree_async_global_2_at_model,
    RowsTreeAsyncGlobalLower.obligation_lb_Cosson2025Asynchronous_tree_async_global_0_at_model⟩

end MobilityMatters.Survey.CollaborativeExploration.RowsTreeAsyncGlobal
