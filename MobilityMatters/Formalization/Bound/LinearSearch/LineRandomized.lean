module

public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.LineRandomized

@[expose] public section

/-!
# The rows of the variant `line_randomized` of the family `linear-search`, bound to its model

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

/-- `obligation_Kao1996Randomized_line_randomized_0` at the variant's model `model_line_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kao1996Randomized_line_randomized_0_at_model : Prop :=
  obligation_Kao1996Randomized_line_randomized_0 (M := model_line_randomized) (hassumptions := model_line_randomized_assumptions)

theorem obligation_Kao1996Randomized_line_randomized_0_at_model_iff : obligation_Kao1996Randomized_line_randomized_0_at_model ↔
    obligation_Kao1996Randomized_line_randomized_0 (M := model_line_randomized) (hassumptions := model_line_randomized_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Kao1996Randomized_line_randomized_0` at the variant's model `model_line_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kao1996Randomized_line_randomized_0_at_model : Prop :=
  obligation_lb_Kao1996Randomized_line_randomized_0 (M := model_line_randomized) (hassumptions := model_line_randomized_assumptions)

theorem obligation_lb_Kao1996Randomized_line_randomized_0_at_model_iff : obligation_lb_Kao1996Randomized_line_randomized_0_at_model ↔
    obligation_lb_Kao1996Randomized_line_randomized_0 (M := model_line_randomized) (hassumptions := model_line_randomized_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_line_randomized` at the variant's model `model_line_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_line_randomized_at_model : Prop :=
  obligation_optimal_time_line_randomized (M := model_line_randomized) (hassumptions := model_line_randomized_assumptions)

theorem obligation_optimal_time_line_randomized_at_model_iff : obligation_optimal_time_line_randomized_at_model ↔
    obligation_optimal_time_line_randomized (M := model_line_randomized) (hassumptions := model_line_randomized_assumptions) :=
  Iff.rfl

end Claims.linear_search
