module

public import MobilityMatters.Survey.MdsAgents.Models.Assumptions.NoKnowledge

@[expose] public section

/-!
# The rows of the variant `no_knowledge` of the family `mds-agents`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.mds_agents

open MobilityMatters.Formalization
open MobilityMatters.Survey.MdsAgents.Models

/-- `obligation_Chand2023Cover_no_knowledge_0` at the variant's model `model_no_knowledge`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Chand2023Cover_no_knowledge_0_at_model : Prop :=
  obligation_Chand2023Cover_no_knowledge_0 (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start)

theorem obligation_Chand2023Cover_no_knowledge_0_at_model_iff : obligation_Chand2023Cover_no_knowledge_0_at_model ↔
    obligation_Chand2023Cover_no_knowledge_0 (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start) :=
  Iff.rfl

/-- The class of instances of `obligation_Chand2023Cover_no_knowledge_0_at_model` has a member that `model_no_knowledge` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Chand2023Cover_no_knowledge_0_at_model_inhabited : Prop :=
  ∃ alg : model_no_knowledge.Algo, ∃ w : model_no_knowledge.World, model_no_knowledge.admits alg w ∧ (fun w => MobilityMatters.Graphs.Rooted w.start) w

/-- `obligation_Chand2026MDS_no_knowledge_1` at the variant's model `model_no_knowledge`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Chand2026MDS_no_knowledge_1_at_model : Prop :=
  obligation_Chand2026MDS_no_knowledge_1 (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions)

theorem obligation_Chand2026MDS_no_knowledge_1_at_model_iff : obligation_Chand2026MDS_no_knowledge_1_at_model ↔
    obligation_Chand2026MDS_no_knowledge_1 (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions) :=
  Iff.rfl

end Claims.mds_agents
