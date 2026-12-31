module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyBridge
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyCore

@[expose] public section

/-!
# Butterfly counting from a dispersed start (hub task 900)

| Source | Lean name | Status |
|---|---|---|
| Chand2025Butterfly, Theorem 4.4 (1), p. 6 (with Theorem 3.5, p. 5; Lemma 4.3) | `obligation_Chand2025Butterfly_butterflies_0` | PROVED (at `_at_model`; deviations of #318 below) |

The bound uses the accepted model with `labelSpace := .powTeam 2` and a given degree bound `D`
(declared deviations of hub task 318). λ known is NOT MODELLED, so the row is stronger than the
source. The goal asks for all per-node butterfly counts in a common round. The total count
(Theorem 4.4 (2)) is NOT STATED. The proof combines the synchronous rule certificate
(`ButterflyCore.exists_bflyCert`) with the bridge to the exact bound claim
(`ButterflyBridge.row_of_bflyCert`).
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.RowsButterfliesRemaining

/-- Chand2025Butterfly, Theorem 4.4 (1), at the accepted butterfly-counting model. -/
theorem obligation_Chand2025Butterfly_butterflies_0 :
    Claims.subgraph_counting_agents.obligation_Chand2025Butterfly_butterflies_0_at_model := by
  obtain ⟨ds, hds, rule, init, out, C, hC⟩ := ButterflyCore.exists_bflyCert
  exact ButterflyBridge.row_of_bflyCert ds hds rule init out C hC

end MobilityMatters.Survey.SubgraphCountingAgents.RowsButterfliesRemaining

#print axioms MobilityMatters.Survey.SubgraphCountingAgents.RowsButterfliesRemaining.obligation_Chand2025Butterfly_butterflies_0
