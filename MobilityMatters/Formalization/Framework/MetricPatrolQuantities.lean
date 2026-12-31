module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Quantities of a metric patrolling instance (task #57, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #57, decision D2, 15 Nov 2026).  The bounds of fault-tolerant
patrolling on graphs (Czyzowicz2017Patrolmen, Theorem 3 and Corollary 1, pp. 933-934) are written
in the **total length of the edges** `|E|`, the **length of a Chinese postman tour** `CPT(G)`, the
**fault budget** `f` of the instance, and the class of **Eulerian** graphs.  The abstract `Model`
carries none of them (and `RealParam` is not extended, since that would edit
`Framework/Core.lean`).  `MetricPatrolQuantities M` carries them beside the model, as
`GraphQuantities` does for task #49: no field of `Model` changes and no existing statement
changes.

A generated row that needs them takes an extra explicit argument `(Q : MetricPatrolQuantities M)`;
the intended instantiation is the genuine one of the metric model,
`MobilityMatters.Assemble.Patrolling.MetricGraph.metricQuantities`
(`Assemble/Patrolling/MetricGraph.lean`).

| quantity | meaning (on a metric patrolling instance) | status |
|---|---|---|
| `edgesLength` | `|E|`, the sum of the lengths of the edges | DEFINED |
| `cptLength` | `CPT(G)`, the least length of a closed walk that traverses every edge | DEFINED |
| `faultBudget` | `f`, the number of robots the adversary may make faulty | DEFINED |
| `eulerian` | the graph has an Eulerian circuit | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **Quantities of a metric patrolling instance** that the abstract `Model` does not carry
(task #57, APPROVAL D2).  Additive: a row that uses them takes `Q` as an extra explicit argument,
and the model supplies the genuine values. -/
structure MetricPatrolQuantities (M : Model) where
  /-- `|E|`: the total length of the edges of the instance's graph -/
  edgesLength : M.World → ℝ
  /-- `CPT(G)`: the length of a Chinese postman tour, the least length of a closed walk that
  traverses every edge of the instance's graph -/
  cptLength : M.World → ℝ
  /-- `f`: the number of robots that the adversary may make faulty in the instance -/
  faultBudget : M.World → ℕ
  /-- the instance's graph is Eulerian: it has a closed walk traversing every edge exactly once -/
  eulerian : M.World → Prop

end MobilityMatters.Formalization
