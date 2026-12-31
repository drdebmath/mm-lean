module

public import MobilityMatters.Survey.Patrolling.Rows.GraphFaultyUpper
public import MobilityMatters.Survey.Patrolling.Rows.GraphFaultyLower

@[expose] public section

/-!
# Fault-tolerant patrolling of a graph: the optimality row

[Czyzowicz2017Patrolmen] (Algorithmica 79 (2017) 925-940), Theorem 3, p. 933, and Corollary 1,
p. 934, over the metric model `MetricGraph.model_graph_faulty_metric` (§1.1, pp. 926-927: a connected
graph with edge lengths, `k` robots of speed at most `1`, at most `f ≤ k - 1` of them faulty).

The row is a conjunction of three statements, each for `k ≥ 2` and `f + 1 ≤ k`:

| Source | Lean | Status |
|---|---|---|
| Theorem 3, p. 933, upper half `(f+1)CPT(G)/k` | `GraphFaultyUpper.obligation_Czyzowicz2017Patrolmen_graph_faulty_0` | PROVED |
| Theorem 3, p. 933, lower half `(f+1)|E|/k` | `GraphFaultyLower.obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0` | PROVED |
| Corollary 1, p. 934, `(f+1)|E|/k` is reached on Eulerian graphs | `GraphFaultyUpper.eulerian_upper` | PROVED |
| The three together: `Claims.patrolling.obligation_optimal_time_graph_faulty_at_model` | `obligation_optimal_time_graph_faulty` | PROVED |

**What the row says.**  The idle time is exactly `(f+1)|E|/k` on Eulerian graphs.  On other graphs the
two bounds of Theorem 3 differ by the factor `CPT(G)/|E|`; the survey's remark that this factor is at
most `2` is not part of the row and is NOT STATED here.

**Scope of the model.**  The graphs are simple: loops and parallel edges are not modelled
(`Assemble/Patrolling/MetricGraph.lean`).
-/

namespace MobilityMatters.Survey.Patrolling.GraphFaultyOptimal

open MobilityMatters.Formalization

/-- **The optimality row of the variant "Graphs with faulty patrollers"**
([Czyzowicz2017Patrolmen], Theorem 3, p. 933, and Corollary 1, p. 934): the upper bound
`(f+1)CPT(G)/k`, the lower bound `(f+1)|E|/k`, and the upper bound `(f+1)|E|/k` on Eulerian graphs. -/
theorem obligation_optimal_time_graph_faulty :
    Claims.patrolling.obligation_optimal_time_graph_faulty_at_model :=
  GraphFaultyUpper.optimal_time_of_lower
    GraphFaultyLower.obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0

end MobilityMatters.Survey.Patrolling.GraphFaultyOptimal
