module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# Graph quantities of an instance (task #49, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #49, option 1, decisions D1-D7, 15 Nov 2026).  The abstract
`Model` knows the size, the number of edges, the degree and the diameter of an instance; the
lower bounds of the dynamic broadcast variants also speak of the **minimum degree**, the
**vertex connectivity**, a **matching bond separating the source from the ignorant agents**,
the **distance from the source to the ignorant agents** and the class of **`2 × b` grids**.
`GraphQuantities M` carries these quantities for a model `M`, beside it and not inside it: no
field of `Model` changes, and every existing model and statement stays as it is.

A generated row that needs one of them takes an extra explicit argument `(Q : GraphQuantities M)`
(D1); the tracker instantiates it with the family's genuine values
(`MobilityMatters.Assemble.BroadcastAgents.broadcastQuantities`).

| quantity | meaning (on a `broadcast-agents` instance) | status |
|---|---|---|
| `minDegree` | the minimum degree `δ` of the underlying graph | DEFINED |
| `vertexConnected k` | `n > k` and deleting fewer than `k` nodes leaves the graph connected | DEFINED |
| `sourceBond` | the largest matching bond with all ignorant starts on one side and the source's start on the other (`0` if none) | DEFINED |
| `sourceDistance` | the largest distance from the source's start to an ignorant agent's start | DEFINED |
| `twoRowGrid` | the underlying graph is a `2 × b` grid, `b ≥ 1` | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **Quantities of the graph and of the start of an instance** that the abstract `Model` does
not carry (task #49, APPROVAL D1).  Additive: a row that uses them takes `Q` as an extra
explicit argument, and the family supplies the genuine values. -/
structure GraphQuantities (M : Model) where
  /-- the minimum degree of the underlying graph -/
  minDegree : M.World → ℕ
  /-- the size of the largest matching bond separating the source's start from every ignorant
  agent's start (`0` when there is none) -/
  sourceBond : M.World → ℕ
  /-- the largest distance in the underlying graph from the source's start to the start of an
  ignorant agent -/
  sourceDistance : M.World → ℕ
  /-- the underlying graph is `k`-vertex-connected -/
  vertexConnected : ℕ → M.World → Prop
  /-- the underlying graph is a `2 × b` grid (`b ≥ 1`) -/
  twoRowGrid : M.World → Prop

end MobilityMatters.Formalization
