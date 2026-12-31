module

public import MobilityMatters.Survey.MisAgents.Models.Assumptions.NoKnowledge

@[expose] public section

/-!
# The rows of the variant `no_knowledge` of the family `mis-agents`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.mis_agents

open MobilityMatters.Formalization
open MobilityMatters.Survey.MisAgents.Models

/-- `obligation_Kshemkalyani2024AgentLE_no_knowledge_0` at the variant's model `model_no_knowledge`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kshemkalyani2024AgentLE_no_knowledge_0_at_model : Prop :=
  obligation_Kshemkalyani2024AgentLE_no_knowledge_0 (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions)

theorem obligation_Kshemkalyani2024AgentLE_no_knowledge_0_at_model_iff : obligation_Kshemkalyani2024AgentLE_no_knowledge_0_at_model ↔
    obligation_Kshemkalyani2024AgentLE_no_knowledge_0 (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions) :=
  Iff.rfl

/-- `obligation_Kaur2026MIS_no_knowledge_1` at the variant's model `model_no_knowledge`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kaur2026MIS_no_knowledge_1_at_model : Prop :=
  obligation_Kaur2026MIS_no_knowledge_1 (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions)

theorem obligation_Kaur2026MIS_no_knowledge_1_at_model_iff : obligation_Kaur2026MIS_no_knowledge_1_at_model ↔
    obligation_Kaur2026MIS_no_knowledge_1 (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions) :=
  Iff.rfl

end Claims.mis_agents
