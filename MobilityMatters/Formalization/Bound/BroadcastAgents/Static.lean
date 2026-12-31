module

public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.Static

@[expose] public section

/-!
# The rows of the variant `static` of the family `broadcast-agents`, bound to its model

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

/-- `obligation_Das2026Broadcast_static_0` at the variant's model `model_static`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Das2026Broadcast_static_0_at_model : Prop :=
  obligation_Das2026Broadcast_static_0 (M := model_static) (hassumptions := model_static_assumptions)

theorem obligation_Das2026Broadcast_static_0_at_model_iff : obligation_Das2026Broadcast_static_0_at_model ↔
    obligation_Das2026Broadcast_static_0 (M := model_static) (hassumptions := model_static_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Moses2026Broadcasting_static_0` at the variant's model `model_static`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Moses2026Broadcasting_static_0_at_model : Prop :=
  obligation_lb_Moses2026Broadcasting_static_0 (M := model_static) (hassumptions := model_static_assumptions)

theorem obligation_lb_Moses2026Broadcasting_static_0_at_model_iff : obligation_lb_Moses2026Broadcasting_static_0_at_model ↔
    obligation_lb_Moses2026Broadcasting_static_0 (M := model_static) (hassumptions := model_static_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_static` at the variant's model `model_static`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_static_at_model : Prop :=
  obligation_optimal_agents_static (M := model_static) (hassumptions := model_static_assumptions)

theorem obligation_optimal_agents_static_at_model_iff : obligation_optimal_agents_static_at_model ↔
    obligation_optimal_agents_static (M := model_static) (hassumptions := model_static_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_static` at the variant's model `model_static`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_static_at_model : Prop :=
  obligation_optimal_time_static (M := model_static) (hassumptions := model_static_assumptions)

theorem obligation_optimal_time_static_at_model_iff : obligation_optimal_time_static_at_model ↔
    obligation_optimal_time_static (M := model_static) (hassumptions := model_static_assumptions) :=
  Iff.rfl

end Claims.broadcast_agents
