module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

@[expose] public section

/-!
# The label pair count is the butterfly count (hub task #2393 split)

| source | Lean name | status |
|---|---|---|
| [Chand2025Butterfly] §4 Phase 2 p. 6 | `bflyPairFormula` | PROVED |

The proof is `ButterflyPhases.bflyPairFormula` (reindexing `ButterflySpec.butterfliesAt_eq_sum_choose`
through the bijective homes and the injective labels).
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPairIdentity

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

/-- On dispersed homes with injective labels on a bipartite graph, `bflyPairs` counts the
butterflies through the home node (from `ButterflySpec.butterfliesAt_eq_sum_choose`). -/
theorem bflyPairFormula : BflyPairFormula := by
  exact MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases.bflyPairFormula

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPairIdentity
