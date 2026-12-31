module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The spanning tree quantity of an instance (task #62, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #62 (2/4) and (3/4), 16 Nov 2026).  The abstract `Model` knows the
size, the number of edges, the (maximum) degree and the diameter of an instance, but not
**`∆*`**, the maximum degree of a minimum degree spanning tree of the underlying graph
([Czyzowicz2017Collisionfree], §3.2, p. 8 (printed; PDF p. 9)).  `SpanningTreeQuantities M`
carries it beside the model and not inside it: no field of `Model` changes, and every existing
model and statement stays as it is.  It is a new structure, not a new field of
`GraphQuantities` (#49), so that structure and its users stay unchanged.

A generated row that needs `∆*` takes an extra explicit argument `(Q : SpanningTreeQuantities M)`;
the family supplies the genuine value
(`MobilityMatters.Assemble.CollisionFree.cfSpanningTreeQuantities`, whose value is
`Graphs.minSpanningTreeDegree` of the graph under the ports), and the statement preview pins the
rows at it.

| quantity | meaning (on a `collision-free-exploration` instance) | status |
|---|---|---|
| `minSpanningTreeDegree` | `∆*`: the maximum degree of a minimum degree spanning tree (an integer) | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **The spanning tree quantity of an instance** that the abstract `Model` does not carry
(task #62).  Additive: a row that uses it takes `Q` as an extra explicit argument, and the
family supplies the genuine value. -/
structure SpanningTreeQuantities (M : Model) where
  /-- `∆*`: the maximum degree of a minimum degree spanning tree of the underlying graph -/
  minSpanningTreeDegree : M.World → ℕ

end MobilityMatters.Formalization
