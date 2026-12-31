module

public import MobilityMatters.Survey.OnlineExploration.Models.EstimatesComplete

@[expose] public section

/-!
# The rows of the variant `estimates_complete` of the family `online-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.online_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.OnlineExploration

/-- `obligation_Gehnen2025Graph_estimates_complete_0` at the variant's model `model_estimates_complete`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Gehnen2025Graph_estimates_complete_0_at_model : Prop :=
  obligation_Gehnen2025Graph_estimates_complete_0 (M := model_estimates_complete) (hassumptions := model_estimates_complete_assumptions)

theorem obligation_Gehnen2025Graph_estimates_complete_0_at_model_iff : obligation_Gehnen2025Graph_estimates_complete_0_at_model ↔
    obligation_Gehnen2025Graph_estimates_complete_0 (M := model_estimates_complete) (hassumptions := model_estimates_complete_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Gehnen2025Graph_estimates_complete_0` at the variant's model `model_estimates_complete`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Gehnen2025Graph_estimates_complete_0_at_model : Prop :=
  obligation_lb_Gehnen2025Graph_estimates_complete_0 (M := model_estimates_complete) (hassumptions := model_estimates_complete_assumptions)

theorem obligation_lb_Gehnen2025Graph_estimates_complete_0_at_model_iff : obligation_lb_Gehnen2025Graph_estimates_complete_0_at_model ↔
    obligation_lb_Gehnen2025Graph_estimates_complete_0 (M := model_estimates_complete) (hassumptions := model_estimates_complete_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_estimates_complete` at the variant's model `model_estimates_complete`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_estimates_complete_at_model : Prop :=
  obligation_optimal_time_estimates_complete (M := model_estimates_complete) (hassumptions := model_estimates_complete_assumptions)

theorem obligation_optimal_time_estimates_complete_at_model_iff : obligation_optimal_time_estimates_complete_at_model ↔
    obligation_optimal_time_estimates_complete (M := model_estimates_complete) (hassumptions := model_estimates_complete_assumptions) :=
  Iff.rfl

end Claims.online_exploration
