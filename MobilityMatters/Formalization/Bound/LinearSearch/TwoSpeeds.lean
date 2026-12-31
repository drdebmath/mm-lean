module

public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.TwoSpeeds

@[expose] public section

/-!
# The rows of the variant `two_speeds` of the family `linear-search`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.linear_search

open MobilityMatters.Formalization
open MobilityMatters.Survey.LinearSearch.Models

/-- `obligation_Chrobak2015GroupSearch_two_speeds_0` at the variant's model `model_two_speeds`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Chrobak2015GroupSearch_two_speeds_0_at_model : Prop :=
  obligation_Chrobak2015GroupSearch_two_speeds_0 (M := model_two_speeds) (hassumptions := model_two_speeds_assumptions)

theorem obligation_Chrobak2015GroupSearch_two_speeds_0_at_model_iff : obligation_Chrobak2015GroupSearch_two_speeds_0_at_model ↔
    obligation_Chrobak2015GroupSearch_two_speeds_0 (M := model_two_speeds) (hassumptions := model_two_speeds_assumptions) :=
  Iff.rfl

/-- `obligation_Bampas2019Speeds_two_speeds_1` at the variant's model `model_two_speeds`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bampas2019Speeds_two_speeds_1_at_model : Prop :=
  obligation_Bampas2019Speeds_two_speeds_1 (M := model_two_speeds) (hassumptions := model_two_speeds_assumptions)

theorem obligation_Bampas2019Speeds_two_speeds_1_at_model_iff : obligation_Bampas2019Speeds_two_speeds_1_at_model ↔
    obligation_Bampas2019Speeds_two_speeds_1 (M := model_two_speeds) (hassumptions := model_two_speeds_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bampas2019Speeds_two_speeds_0` at the variant's model `model_two_speeds`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bampas2019Speeds_two_speeds_0_at_model : Prop :=
  obligation_lb_Bampas2019Speeds_two_speeds_0 (M := model_two_speeds) (hassumptions := model_two_speeds_assumptions)

theorem obligation_lb_Bampas2019Speeds_two_speeds_0_at_model_iff : obligation_lb_Bampas2019Speeds_two_speeds_0_at_model ↔
    obligation_lb_Bampas2019Speeds_two_speeds_0 (M := model_two_speeds) (hassumptions := model_two_speeds_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_two_speeds` at the variant's model `model_two_speeds`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_two_speeds_at_model : Prop :=
  obligation_optimal_time_two_speeds (M := model_two_speeds) (hassumptions := model_two_speeds_assumptions)

theorem obligation_optimal_time_two_speeds_at_model_iff : obligation_optimal_time_two_speeds_at_model ↔
    obligation_optimal_time_two_speeds (M := model_two_speeds) (hassumptions := model_two_speeds_assumptions) :=
  Iff.rfl

end Claims.linear_search
