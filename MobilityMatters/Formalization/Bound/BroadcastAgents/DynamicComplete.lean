module

public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicComplete

@[expose] public section

/-!
# The rows of the variant `dynamic_complete` of the family `broadcast-agents`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.broadcast_agents

open MobilityMatters.Formalization
open MobilityMatters.Survey.BroadcastAgents.Models

/-- `obligation_Das2026Broadcast_dynamic_complete_0` at the variant's model `model_dynamic_complete`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Das2026Broadcast_dynamic_complete_0_at_model : Prop :=
  obligation_Das2026Broadcast_dynamic_complete_0 (M := model_dynamic_complete) (hassumptions := model_dynamic_complete_assumptions)

theorem obligation_Das2026Broadcast_dynamic_complete_0_at_model_iff : obligation_Das2026Broadcast_dynamic_complete_0_at_model ↔
    obligation_Das2026Broadcast_dynamic_complete_0 (M := model_dynamic_complete) (hassumptions := model_dynamic_complete_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Das2026Broadcast_dynamic_complete_0` at the variant's model `model_dynamic_complete`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Das2026Broadcast_dynamic_complete_0_at_model : Prop :=
  obligation_lb_Das2026Broadcast_dynamic_complete_0 (M := model_dynamic_complete) (hassumptions := model_dynamic_complete_assumptions)

theorem obligation_lb_Das2026Broadcast_dynamic_complete_0_at_model_iff : obligation_lb_Das2026Broadcast_dynamic_complete_0_at_model ↔
    obligation_lb_Das2026Broadcast_dynamic_complete_0 (M := model_dynamic_complete) (hassumptions := model_dynamic_complete_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_dynamic_complete` at the variant's model `model_dynamic_complete`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_dynamic_complete_at_model : Prop :=
  obligation_optimal_agents_dynamic_complete (M := model_dynamic_complete) (hassumptions := model_dynamic_complete_assumptions)

theorem obligation_optimal_agents_dynamic_complete_at_model_iff : obligation_optimal_agents_dynamic_complete_at_model ↔
    obligation_optimal_agents_dynamic_complete (M := model_dynamic_complete) (hassumptions := model_dynamic_complete_assumptions) :=
  Iff.rfl

end Claims.broadcast_agents
