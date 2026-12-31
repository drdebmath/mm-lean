module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGrid
public import MobilityMatters.Graphs.GridPortGraph

@[expose] public section

/-!
# Local orientation on a square grid

| Source | Lean name | Status |
| --- | --- | --- |
| Banerjee2025OrientedGridsFT, pp. 2 and 7, straight-line movement | `StraightThrough`, `SquareGridOriented.meaning` | DEFINED |

The robot can continue in a straight line using its degree, entry port and
the reverse port on the entry edge, which the graph-agent view exposes as
`arrival entry`. The grid coordinates specify correctness of the rule.
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridOriented

open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Graphs.GridPortGraph

/-- A single local rule works at every node where straight continuation is possible. -/
def StraightThrough {V : Type*} {D side : ℕ} (G : PortGraph V D)
    (coords : V ≃ Fin side × Fin side) : Prop :=
  ∃ straight : ℕ → Fin D → Fin D → Fin D,
    ∀ (v : V) (q : Fin D) (d : Dir), q.val < G.degree v →
      inB (coords v) d → coords (G.nbr v q) = stepDir (coords v) d →
      inB (coords v) (opp d) →
      let p := straight (G.degree v) q (G.rev v q)
      p.val < G.degree v ∧ coords (G.nbr v p) = stepDir (coords v) (opp d)

/-- A connected square grid with ports supporting straight continuation. -/
def meaning : Meaning where
  ok w := w.H.Connected ∧ ∃ side, ∃ coords : w.H ≃g gridGraph side side,
    StraightThrough w.G coords.toEquiv
  connected := True
  bipartite := false

/-- Forget the straight-through rule while retaining the square topology. -/
theorem isSquareGrid {w : GraphAgentInstance} (h : meaning.ok w) :
    SquareGrid.meaning.ok w := by
  obtain ⟨hconn, side, coords, _⟩ := h
  exact ⟨hconn, side, ⟨coords⟩⟩

/-- Either edge leaving a corner lies on a side of the square. -/
theorem corner_port_along_side {w : GraphAgentInstance} {side : ℕ}
    (coords : w.H ≃g gridGraph side side) (v : Fin w.n) (p : Fin w.D)
    (hp : p.val < w.G.degree v)
    (hrow : (coords v).1.val = 0 ∨ (coords v).1.val + 1 = side)
    (hcol : (coords v).2.val = 0 ∨ (coords v).2.val + 1 = side) :
    ((coords (w.G.nbr v p)).1 = (coords v).1 ∧
      ((coords v).1.val = 0 ∨ (coords v).1.val + 1 = side)) ∨
    ((coords (w.G.nbr v p)).2 = (coords v).2 ∧
      ((coords v).2.val = 0 ∨ (coords v).2.val + 1 = side)) := by
  have hadj := coords.map_adj_iff.mpr ((w.compat v (w.G.nbr v p)).2 ⟨p, hp, rfl⟩)
  rw [gridGraph_adj_iff] at hadj
  exact hadj.elim (fun h => Or.inl ⟨Fin.ext h.1.symm, hrow⟩)
    (fun h => Or.inr ⟨Fin.ext h.1.symm, hcol⟩)

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridOriented
