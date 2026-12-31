module

public import MobilityMatters.Survey.SubgraphCountingAgents.Models.Assumptions.Butterflies

@[expose] public section

/-!
# The rows of the variant `butterflies` of the family `subgraph-counting-agents`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.subgraph_counting_agents

open MobilityMatters.Formalization
open MobilityMatters.Survey.SubgraphCountingAgents.Models

/-- `obligation_Chand2025Butterfly_butterflies_0` at the variant's model `model_butterflies`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Chand2025Butterfly_butterflies_0_at_model : Prop :=
  obligation_Chand2025Butterfly_butterflies_0 (M := model_butterflies) (hassumptions := model_butterflies_assumptions)

theorem obligation_Chand2025Butterfly_butterflies_0_at_model_iff : obligation_Chand2025Butterfly_butterflies_0_at_model ↔
    obligation_Chand2025Butterfly_butterflies_0 (M := model_butterflies) (hassumptions := model_butterflies_assumptions) :=
  Iff.rfl

end Claims.subgraph_counting_agents
