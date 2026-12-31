module

public import MobilityMatters.Survey.LinearSearch.EmergingModels

@[expose] public section

/-!
# The rows of the variant `line_emerging` of the family `linear-search`, bound to its model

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
open MobilityMatters.Survey.LinearSearch.EmergingModels

/-- `obligation_Georgiou2026Emerging_line_emerging_0` at the variant's model `model_line_emerging`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Georgiou2026Emerging_line_emerging_0_at_model : Prop :=
  obligation_Georgiou2026Emerging_line_emerging_0 (M := model_line_emerging) (hassumptions := model_line_emerging_assumptions)

theorem obligation_Georgiou2026Emerging_line_emerging_0_at_model_iff : obligation_Georgiou2026Emerging_line_emerging_0_at_model ↔
    obligation_Georgiou2026Emerging_line_emerging_0 (M := model_line_emerging) (hassumptions := model_line_emerging_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Georgiou2026Emerging_line_emerging_0` at the variant's model `model_line_emerging`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Georgiou2026Emerging_line_emerging_0_at_model : Prop :=
  obligation_lb_Georgiou2026Emerging_line_emerging_0 (M := model_line_emerging) (hassumptions := model_line_emerging_assumptions)

theorem obligation_lb_Georgiou2026Emerging_line_emerging_0_at_model_iff : obligation_lb_Georgiou2026Emerging_line_emerging_0_at_model ↔
    obligation_lb_Georgiou2026Emerging_line_emerging_0 (M := model_line_emerging) (hassumptions := model_line_emerging_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_line_emerging` at the variant's model `model_line_emerging`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_line_emerging_at_model : Prop :=
  obligation_optimal_time_line_emerging (M := model_line_emerging) (hassumptions := model_line_emerging_assumptions)

theorem obligation_optimal_time_line_emerging_at_model_iff : obligation_optimal_time_line_emerging_at_model ↔
    obligation_optimal_time_line_emerging (M := model_line_emerging) (hassumptions := model_line_emerging_assumptions) :=
  Iff.rfl

end Claims.linear_search
