module

public import MobilityMatters.Survey.OnlineExploration.VisitingModels

@[expose] public section

/-!
# The rows of the variant `cycles` of the family `online-exploration`, bound to its model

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
open MobilityMatters.Survey.OnlineExploration.VisitingModels

/-- `obligation_Miyazaki2009Restricted_cycles_0` at the variant's model `model_cycles`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Miyazaki2009Restricted_cycles_0_at_model : Prop :=
  obligation_Miyazaki2009Restricted_cycles_0 (M := model_cycles) (hassumptions := model_cycles_assumptions)

theorem obligation_Miyazaki2009Restricted_cycles_0_at_model_iff : obligation_Miyazaki2009Restricted_cycles_0_at_model ↔
    obligation_Miyazaki2009Restricted_cycles_0 (M := model_cycles) (hassumptions := model_cycles_assumptions) :=
  Iff.rfl

/-- `obligation_Baligacs2026Randomization_cycles_1` at the variant's model `model_cycles`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Baligacs2026Randomization_cycles_1_at_model : Prop :=
  obligation_Baligacs2026Randomization_cycles_1 (M := model_cycles) (hassumptions := model_cycles_assumptions)

theorem obligation_Baligacs2026Randomization_cycles_1_at_model_iff : obligation_Baligacs2026Randomization_cycles_1_at_model ↔
    obligation_Baligacs2026Randomization_cycles_1 (M := model_cycles) (hassumptions := model_cycles_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Miyazaki2009Restricted_cycles_0` at the variant's model `model_cycles`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Miyazaki2009Restricted_cycles_0_at_model : Prop :=
  obligation_lb_Miyazaki2009Restricted_cycles_0 (M := model_cycles) (hassumptions := model_cycles_assumptions)

theorem obligation_lb_Miyazaki2009Restricted_cycles_0_at_model_iff : obligation_lb_Miyazaki2009Restricted_cycles_0_at_model ↔
    obligation_lb_Miyazaki2009Restricted_cycles_0 (M := model_cycles) (hassumptions := model_cycles_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_cycles` at the variant's model `model_cycles`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_cycles_at_model : Prop :=
  obligation_optimal_time_cycles (M := model_cycles) (hassumptions := model_cycles_assumptions)

theorem obligation_optimal_time_cycles_at_model_iff : obligation_optimal_time_cycles_at_model ↔
    obligation_optimal_time_cycles (M := model_cycles) (hassumptions := model_cycles_assumptions) :=
  Iff.rfl

end Claims.online_exploration
