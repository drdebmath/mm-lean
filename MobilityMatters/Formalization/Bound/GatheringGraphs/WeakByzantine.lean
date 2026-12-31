module

public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.WeakByzantine
public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows

@[expose] public section

/-!
# The rows of the variant `weak_byzantine` of the family `gathering-graphs`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering_graphs

open MobilityMatters.Formalization
open MobilityMatters.Survey.GatheringGraphs.Models

/-- `obligation_Dieudonne2014Mischief_weak_byzantine_0` at the variant's model `model_weak_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dieudonne2014Mischief_weak_byzantine_0_at_model : Prop :=
  obligation_Dieudonne2014Mischief_weak_byzantine_0 (M := model_weak_byzantine) (hassumptions := model_weak_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwUW)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwKW)
    (_hassumptionsU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwUW_assumptions)
    (_hassumptionsK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwKW_assumptions)
    (nU := fun _ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) => MobilityMatters.Assemble.GraphAgents.instanceSize w)
    (lU := fun _ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.goodLabelLen w)
    (nK := fun _ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance × ℕ) => MobilityMatters.Assemble.GraphAgents.instanceSize w.1)
    (lK := fun _ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance × ℕ) => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.goodLabelLen w.1)

theorem obligation_Dieudonne2014Mischief_weak_byzantine_0_at_model_iff : obligation_Dieudonne2014Mischief_weak_byzantine_0_at_model ↔
    obligation_Dieudonne2014Mischief_weak_byzantine_0 (M := model_weak_byzantine) (hassumptions := model_weak_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwUW)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwKW)
    (_hassumptionsU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwUW_assumptions)
    (_hassumptionsK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwKW_assumptions)
    (nU := fun _ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) => MobilityMatters.Assemble.GraphAgents.instanceSize w)
    (lU := fun _ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.goodLabelLen w)
    (nK := fun _ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance × ℕ) => MobilityMatters.Assemble.GraphAgents.instanceSize w.1)
    (lK := fun _ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance × ℕ) => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.goodLabelLen w.1) :=
  Iff.rfl

/-- `obligation_lb_Dieudonne2014Mischief_weak_byzantine_0` at the variant's model `model_weak_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model : Prop :=
  obligation_lb_Dieudonne2014Mischief_weak_byzantine_0 (M := model_weak_byzantine) (hassumptions := model_weak_byzantine_assumptions)
    (F := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwUW)
    (_hassumptionsF := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwUW_assumptions)
    (stop := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFwUW f alg w ⊤)

theorem obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model_iff : obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model ↔
    obligation_lb_Dieudonne2014Mischief_weak_byzantine_0 (M := model_weak_byzantine) (hassumptions := model_weak_byzantine_assumptions)
    (F := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwUW)
    (_hassumptionsF := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwUW_assumptions)
    (stop := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFwUW f alg w ⊤) :=
  Iff.rfl

/-- `obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1` at the variant's model `model_weak_byzantine`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1_at_model : Prop :=
  obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1 (M := model_weak_byzantine) (hassumptions := model_weak_byzantine_assumptions)

theorem obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1_at_model_iff : obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1_at_model ↔
    obligation_lb_Hirose2025SelfStabilizing_weak_byzantine_1 (M := model_weak_byzantine) (hassumptions := model_weak_byzantine_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_team_weak_byzantine` at the variant's model `model_weak_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_team_weak_byzantine_at_model : Prop :=
  obligation_optimal_team_weak_byzantine (M := model_weak_byzantine) (hassumptions := model_weak_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwUW)
    (_hassumptionsFU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwUW_assumptions)
    (stopU := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFwUW f alg w ⊤)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwKW)
    (_hassumptionsFK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwKW_assumptions)
    (stopK := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFwKW f alg w ⊤)

theorem obligation_optimal_team_weak_byzantine_at_model_iff : obligation_optimal_team_weak_byzantine_at_model ↔
    obligation_optimal_team_weak_byzantine (M := model_weak_byzantine) (hassumptions := model_weak_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwUW)
    (_hassumptionsFU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwUW_assumptions)
    (stopU := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFwUW f alg w ⊤)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FwKW)
    (_hassumptionsFK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FwKW_assumptions)
    (stopK := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFwKW f alg w ⊤) :=
  Iff.rfl

end Claims.gathering_graphs
