module

public import MobilityMatters.Survey.Exploration.Models.Assumptions.Stop

@[expose] public section

/-!
# The rows of the variant `stop` of the family `exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.Exploration.Models

/-- `obligation_lb_Dieudonne2012Tokens_stop_0` at the variant's model `model_stop`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dieudonne2012Tokens_stop_0_at_model : Prop :=
  obligation_lb_Dieudonne2012Tokens_stop_0 (M := model_stop) (hassumptions := model_stop_assumptions)

theorem obligation_lb_Dieudonne2012Tokens_stop_0_at_model_iff : obligation_lb_Dieudonne2012Tokens_stop_0_at_model ↔
    obligation_lb_Dieudonne2012Tokens_stop_0 (M := model_stop) (hassumptions := model_stop_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dieudonne2012Tokens_stop_1` at the variant's model `model_stop`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dieudonne2012Tokens_stop_1_at_model : Prop :=
  obligation_lb_Dieudonne2012Tokens_stop_1 (M := model_stop) (hassumptions := model_stop_assumptions)

theorem obligation_lb_Dieudonne2012Tokens_stop_1_at_model_iff : obligation_lb_Dieudonne2012Tokens_stop_1_at_model ↔
    obligation_lb_Dieudonne2012Tokens_stop_1 (M := model_stop) (hassumptions := model_stop_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_memory_stop` at the variant's model `model_stop`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_memory_stop_at_model : Prop :=
  obligation_optimal_memory_stop (M := model_stop) (hassumptions := model_stop_assumptions)

theorem obligation_optimal_memory_stop_at_model_iff : obligation_optimal_memory_stop_at_model ↔
    obligation_optimal_memory_stop (M := model_stop) (hassumptions := model_stop_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_stop` at the variant's model `model_stop`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_stop_at_model : Prop :=
  obligation_optimal_time_stop (M := model_stop) (hassumptions := model_stop_assumptions)

theorem obligation_optimal_time_stop_at_model_iff : obligation_optimal_time_stop_at_model ↔
    obligation_optimal_time_stop (M := model_stop) (hassumptions := model_stop_assumptions) :=
  Iff.rfl

end Claims.exploration
