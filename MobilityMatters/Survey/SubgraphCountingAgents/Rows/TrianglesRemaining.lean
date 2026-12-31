module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleBridge
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCore

@[expose] public section

/-!
# Triangle counting from an arbitrary start

| Source | Lean name | Status |
|---|---|---|
| Chand2026Triangle, Theorem 2 (1)–(2), p. 9 | `obligation_Chand2026Triangle_triangles_0` | PROVED (own dispersion rule and declared deviations, see below) |

The bound uses the accepted model with `labelSpace := .powTeam 2` and a
given degree bound `D`. The goal asks for all per-node triangle counts in a
common round. The proof combines the synchronous rule certificate with
the bridge to the exact bound claim.

Differences from the source:
* The dispersion and spanning-tree phase is our own token-head rule. It is not a transcription
  of the election that the paper cites for its Theorem 1.
* `D` is the engine's degree bound, given to the program, where the paper has the maximum
  degree `Δ` (`D ≥ Δ`).
* Identifiers are the engine's `.powTeam 2` label space, that is `c = 2` in the paper's
  range `[0, n^c]`.
* The time is that of a common round in which every node is occupied and every robot reports
  its count.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.RowsTrianglesRemaining

/-- Chand2026Triangle, Theorem 2 (1)–(2), at the accepted triangle-counting model. -/
theorem obligation_Chand2026Triangle_triangles_0 :
    Claims.subgraph_counting_agents.obligation_Chand2026Triangle_triangles_0_at_model := by
  obtain ⟨ds, hds, rule, init, out, C, hC⟩ := TriangleCore.exists_triCert
  exact TriangleBridge.row_of_triCert ds hds rule init out C hC

end MobilityMatters.Survey.SubgraphCountingAgents.RowsTrianglesRemaining

#print axioms MobilityMatters.Survey.SubgraphCountingAgents.RowsTrianglesRemaining.obligation_Chand2026Triangle_triangles_0
