module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# A connected instance has at least `n − 1` edges (dedup of hub task 4885)

One copy of `n_le_edges`, formerly proved identically in `IDDFSSolver`, `Rows/Async` and `Rows/Base`.

| source | Lean name | status |
|---|---|---|
| graph fact (connected graph, `n ≤ m + 1`) | `MobilityMatters.Survey.Dispersion.Shared.n_le_edges` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Assemble.GraphAgents

/-- **A connected graph has at least `n − 1` edges.** Used by `IDDFSSolver.n_le_edges`,
`RowsAsync.n_le_edges` and `RowsBase.n_le_edges`. -/
theorem n_le_edges (w : GraphAgentInstance) (hc : w.H.Connected) :
    w.n ≤ instanceEdges w + 1 := by
  let := w.hAdj
  have := hc.card_vert_le_card_edgeSet_add_one
  unfold instanceEdges
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at this
  exact this

end MobilityMatters.Survey.Dispersion.Shared
