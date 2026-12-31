module

public import MobilityMatters.Survey.DynamicExploration.Models.Assumptions.V1Interval
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted

@[expose] public section

/-!
# The rows of the variant `v_1_interval` of the family `dynamic-exploration`, bound to its model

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
open MobilityMatters.Survey.DynamicExploration.Models

/-- `obligation_Dobrev2020Exploration_v_1_interval_0` at the variant's model `model_v_1_interval`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dobrev2020Exploration_v_1_interval_0_at_model : Prop :=
  obligation_Dobrev2020Exploration_v_1_interval_0 (M := model_v_1_interval) (hassumptions := model_v_1_interval_assumptions)

theorem obligation_Dobrev2020Exploration_v_1_interval_0_at_model_iff : obligation_Dobrev2020Exploration_v_1_interval_0_at_model ↔
    obligation_Dobrev2020Exploration_v_1_interval_0 (M := model_v_1_interval) (hassumptions := model_v_1_interval_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dobrev2020Exploration_v_1_interval_0` at the variant's model `model_v_1_interval`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model : Prop :=
  obligation_lb_Dobrev2020Exploration_v_1_interval_0 (M := model_v_1_interval) (hassumptions := model_v_1_interval_assumptions)
    (instances := fun w => MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning.ok w.start)

theorem obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_iff : obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model ↔
    obligation_lb_Dobrev2020Exploration_v_1_interval_0 (M := model_v_1_interval) (hassumptions := model_v_1_interval_assumptions)
    (instances := fun w => MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning.ok w.start) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model` has a member that `model_v_1_interval` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Dobrev2020Exploration_v_1_interval_0_at_model_inhabited : Prop :=
  ∃ alg : model_v_1_interval.Algo, ∃ w : model_v_1_interval.World, model_v_1_interval.admits alg w ∧ (fun w => MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning.ok w.start) w

end Claims.dynamic_exploration
