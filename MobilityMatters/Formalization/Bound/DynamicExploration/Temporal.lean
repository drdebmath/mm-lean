module

public import MobilityMatters.Survey.DynamicExploration.TemporalModel

@[expose] public section

/-!
# The rows of the variant `temporal` of the family `dynamic-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.dynamic_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.DynamicExploration.TemporalModel

/-- `obligation_Gotoh2021Dynamic_temporal_0` at the variant's model `model_temporal`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`).  `Q.evanescence w` is the instance's budget `eta`, at least the number of transient edges of every temporal graph the instance admits ([Gotoh2021Dynamic] §3.1, p. 5). -/
def obligation_Gotoh2021Dynamic_temporal_0_at_model : Prop :=
  obligation_Gotoh2021Dynamic_temporal_0 (M := model_temporal) (hassumptions := model_temporal_assumptions)
    (Q := MobilityMatters.Assemble.GraphAgents.TemporalBudget.temporalQuantities)

theorem obligation_Gotoh2021Dynamic_temporal_0_at_model_iff : obligation_Gotoh2021Dynamic_temporal_0_at_model ↔
    obligation_Gotoh2021Dynamic_temporal_0 (M := model_temporal) (hassumptions := model_temporal_assumptions)
    (Q := MobilityMatters.Assemble.GraphAgents.TemporalBudget.temporalQuantities) :=
  Iff.rfl

/-- `obligation_lb_Gotoh2021Dynamic_temporal_0` at the variant's model `model_temporal`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`).  `Q.evanescence w` is the instance's budget `eta`, at least the number of transient edges of every temporal graph the instance admits ([Gotoh2021Dynamic] §3.1, p. 5). -/
def obligation_lb_Gotoh2021Dynamic_temporal_0_at_model : Prop :=
  obligation_lb_Gotoh2021Dynamic_temporal_0 (M := model_temporal) (hassumptions := model_temporal_assumptions)
    (Q := MobilityMatters.Assemble.GraphAgents.TemporalBudget.temporalQuantities)

theorem obligation_lb_Gotoh2021Dynamic_temporal_0_at_model_iff : obligation_lb_Gotoh2021Dynamic_temporal_0_at_model ↔
    obligation_lb_Gotoh2021Dynamic_temporal_0 (M := model_temporal) (hassumptions := model_temporal_assumptions)
    (Q := MobilityMatters.Assemble.GraphAgents.TemporalBudget.temporalQuantities) :=
  Iff.rfl

/-- `obligation_optimal_agents_temporal` at the variant's model `model_temporal`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`).  `Q.evanescence w` is the instance's budget `eta`, at least the number of transient edges of every temporal graph the instance admits ([Gotoh2021Dynamic] §3.1, p. 5). -/
def obligation_optimal_agents_temporal_at_model : Prop :=
  obligation_optimal_agents_temporal (M := model_temporal) (hassumptions := model_temporal_assumptions)
    (Q := MobilityMatters.Assemble.GraphAgents.TemporalBudget.temporalQuantities)

theorem obligation_optimal_agents_temporal_at_model_iff : obligation_optimal_agents_temporal_at_model ↔
    obligation_optimal_agents_temporal (M := model_temporal) (hassumptions := model_temporal_assumptions)
    (Q := MobilityMatters.Assemble.GraphAgents.TemporalBudget.temporalQuantities) :=
  Iff.rfl

end Claims.dynamic_exploration
