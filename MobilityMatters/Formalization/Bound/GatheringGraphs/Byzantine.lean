module

public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
public import MobilityMatters.Survey.GatheringGraphs.StrongTeamRows

@[expose] public section

/-!
# The rows of the variant `byzantine` of the family `gathering-graphs`, bound to its model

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

/-- `obligation_Dieudonne2014Mischief_byzantine_0` at the variant's model `model_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dieudonne2014Mischief_byzantine_0_at_model : Prop :=
  obligation_Dieudonne2014Mischief_byzantine_0 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsUW)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsKW)
    (_hassumptionsU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsUW_assumptions)
    (_hassumptionsK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsKW_assumptions)

theorem obligation_Dieudonne2014Mischief_byzantine_0_at_model_iff : obligation_Dieudonne2014Mischief_byzantine_0_at_model ↔
    obligation_Dieudonne2014Mischief_byzantine_0 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsUW)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsKW)
    (_hassumptionsU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsUW_assumptions)
    (_hassumptionsK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsKW_assumptions) :=
  Iff.rfl

/-- `obligation_Bouchard2016Byzantine_byzantine_1` at the variant's model `model_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bouchard2016Byzantine_byzantine_1_at_model : Prop :=
  obligation_Bouchard2016Byzantine_byzantine_1 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsUW)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsKW)
    (_hassumptionsU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsUW_assumptions)
    (_hassumptionsK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsKW_assumptions)

theorem obligation_Bouchard2016Byzantine_byzantine_1_at_model_iff : obligation_Bouchard2016Byzantine_byzantine_1_at_model ↔
    obligation_Bouchard2016Byzantine_byzantine_1 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsUW)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsKW)
    (_hassumptionsU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsUW_assumptions)
    (_hassumptionsK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsKW_assumptions) :=
  Iff.rfl

/-- `obligation_Bouchard2022Polynomial_byzantine_2` at the variant's model `model_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bouchard2022Polynomial_byzantine_2_at_model : Prop :=
  obligation_Bouchard2022Polynomial_byzantine_2 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (S := MobilityMatters.Survey.GatheringGraphs.StrongTeamRows.model_strongTeam)
    (_hassumptionsS := (MobilityMatters.Survey.GatheringGraphs.StrongTeamRows.model_strongTeam_assumptions 0).1)
    (budget := fun w => w.2.2)
    (good := fun w => w.1.goodCount)
    (minLen := fun w => MobilityMatters.Survey.GatheringGraphs.StrongTeamRows.goodMinLen w.1)

theorem obligation_Bouchard2022Polynomial_byzantine_2_at_model_iff : obligation_Bouchard2022Polynomial_byzantine_2_at_model ↔
    obligation_Bouchard2022Polynomial_byzantine_2 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (S := MobilityMatters.Survey.GatheringGraphs.StrongTeamRows.model_strongTeam)
    (_hassumptionsS := (MobilityMatters.Survey.GatheringGraphs.StrongTeamRows.model_strongTeam_assumptions 0).1)
    (budget := fun w => w.2.2)
    (good := fun w => w.1.goodCount)
    (minLen := fun w => MobilityMatters.Survey.GatheringGraphs.StrongTeamRows.goodMinLen w.1) :=
  Iff.rfl

/-- `obligation_lb_Dieudonne2014Mischief_byzantine_0` at the variant's model `model_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model : Prop :=
  obligation_lb_Dieudonne2014Mischief_byzantine_0 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (F := MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels.FsK)
    (_hassumptionsF := fun _ => rfl)

theorem obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model_iff : obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model ↔
    obligation_lb_Dieudonne2014Mischief_byzantine_0 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (F := MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels.FsK)
    (_hassumptionsF := fun _ => rfl) :=
  Iff.rfl

/-- `obligation_lb_Dieudonne2014Mischief_byzantine_1` at the variant's model `model_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dieudonne2014Mischief_byzantine_1_at_model : Prop :=
  obligation_lb_Dieudonne2014Mischief_byzantine_1 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (F := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsUW)
    (_hassumptionsF := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsUW_assumptions)
    (stop := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFsUW f alg w ⊤)

theorem obligation_lb_Dieudonne2014Mischief_byzantine_1_at_model_iff : obligation_lb_Dieudonne2014Mischief_byzantine_1_at_model ↔
    obligation_lb_Dieudonne2014Mischief_byzantine_1 (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (F := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsUW)
    (_hassumptionsF := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsUW_assumptions)
    (stop := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFsUW f alg w ⊤) :=
  Iff.rfl

/-- `obligation_optimal_team_byzantine` at the variant's model `model_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_team_byzantine_at_model : Prop :=
  obligation_optimal_team_byzantine (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsUW)
    (_hassumptionsFU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsUW_assumptions)
    (stopU := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFsUW f alg w ⊤)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsKW)
    (_hassumptionsFK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsKW_assumptions)
    (stopK := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFsKW f alg w ⊤)

theorem obligation_optimal_team_byzantine_at_model_iff : obligation_optimal_team_byzantine_at_model ↔
    obligation_optimal_team_byzantine (M := model_byzantine) (hassumptions := model_byzantine_assumptions)
    (FU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsUW)
    (_hassumptionsFU := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsUW_assumptions)
    (stopU := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFsUW f alg w ⊤)
    (FK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels.FsKW)
    (_hassumptionsFK := MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.FsKW_assumptions)
    (stopK := fun f alg w => MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows.stopFsKW f alg w ⊤) :=
  Iff.rfl

end Claims.gathering_graphs
