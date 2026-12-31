module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Grid

@[expose] public section

/-!
# Square-grid topology for graph agents

| Source | Lean name | Status |
| --- | --- | --- |
| Kshemkalyani2020Grids, Theorem 1.2, p. 3; Banerjee2025OrientedGridsFT, Theorems 1 and 3 | `SquareGrid.meaning` | DEFINED |
| Forgetting equal side lengths | `SquareGrid.isGrid` | PROVED |

The topology of these square-grid variants requires equal side lengths.
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGrid

open MobilityMatters.Graphs

/-- A connected graph isomorphic to a square grid. -/
def meaning : Meaning where
  ok w := w.H.Connected ∧ ∃ side, Nonempty (w.H ≃g gridGraph side side)
  connected := True
  bipartite := false

/-- A square grid is a rectangular grid. -/
theorem isGrid {w : GraphAgentInstance} (h : meaning.ok w) : Grid.meaning.ok w := by
  obtain ⟨hconn, side, hiso⟩ := h
  exact ⟨hconn, side, side, hiso⟩

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGrid
