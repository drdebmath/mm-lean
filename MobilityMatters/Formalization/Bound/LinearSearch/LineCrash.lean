module

public import MobilityMatters.Survey.LinearSearch.Models.Assumptions.LineCrash

@[expose] public section

/-!
# The rows of the variant `line_crash` of the family `linear-search`, bound to its model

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

/-- `obligation_Czyzowicz2019FaultyLine_line_crash_0` at the variant's model `model_line_crash`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2019FaultyLine_line_crash_0_at_model : Prop :=
  obligation_Czyzowicz2019FaultyLine_line_crash_0 (M := model_line_crash) (hassumptions := model_line_crash_assumptions)

theorem obligation_Czyzowicz2019FaultyLine_line_crash_0_at_model_iff : obligation_Czyzowicz2019FaultyLine_line_crash_0_at_model ↔
    obligation_Czyzowicz2019FaultyLine_line_crash_0 (M := model_line_crash) (hassumptions := model_line_crash_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Kupavskii2018Lower_line_crash_0` at the variant's model `model_line_crash`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kupavskii2018Lower_line_crash_0_at_model : Prop :=
  obligation_lb_Kupavskii2018Lower_line_crash_0 (M := model_line_crash) (hassumptions := model_line_crash_assumptions)

theorem obligation_lb_Kupavskii2018Lower_line_crash_0_at_model_iff : obligation_lb_Kupavskii2018Lower_line_crash_0_at_model ↔
    obligation_lb_Kupavskii2018Lower_line_crash_0 (M := model_line_crash) (hassumptions := model_line_crash_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_line_crash` at the variant's model `model_line_crash`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_line_crash_at_model : Prop :=
  obligation_optimal_time_line_crash (M := model_line_crash) (hassumptions := model_line_crash_assumptions)

theorem obligation_optimal_time_line_crash_at_model_iff : obligation_optimal_time_line_crash_at_model ↔
    obligation_optimal_time_line_crash (M := model_line_crash) (hassumptions := model_line_crash_assumptions) :=
  Iff.rfl

end Claims.linear_search
