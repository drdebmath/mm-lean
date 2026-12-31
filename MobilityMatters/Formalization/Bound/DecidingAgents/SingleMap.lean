module

public import MobilityMatters.Survey.DecidingAgents.Models.Assumptions.SingleMap

@[expose] public section

/-!
# The rows of the variant `single_map` of the family `deciding-agents`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.deciding_agents

open MobilityMatters.Formalization
open MobilityMatters.Survey.DecidingAgents.Models

/-- `obligation_Fraigniaud2017Decidability_single_map_0` at the variant's model `model_single_map`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Fraigniaud2017Decidability_single_map_0_at_model : Prop :=
  obligation_Fraigniaud2017Decidability_single_map_0 (M := model_single_map) (hassumptions := model_single_map_assumptions)

theorem obligation_Fraigniaud2017Decidability_single_map_0_at_model_iff : obligation_Fraigniaud2017Decidability_single_map_0_at_model ↔
    obligation_Fraigniaud2017Decidability_single_map_0 (M := model_single_map) (hassumptions := model_single_map_assumptions) :=
  Iff.rfl

end Claims.deciding_agents
