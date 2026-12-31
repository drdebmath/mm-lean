module

public import MobilityMatters.Survey.HybridMaintenance.Models.LineManyNoDirection

@[expose] public section

/-!
# The rows of the variant `line_many_no_direction` of the family `hybrid-maintenance`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.hybrid_maintenance

open MobilityMatters.Formalization
open MobilityMatters.Survey.HybridMaintenance.Models

/-- `obligation_optimal_time_line_many_no_direction` at the variant's model `model_line_many_no_direction`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_line_many_no_direction_at_model : Prop :=
  obligation_optimal_time_line_many_no_direction (M := model_line_many_no_direction) (hassumptions := model_line_many_no_direction_assumptions)

theorem obligation_optimal_time_line_many_no_direction_at_model_iff : obligation_optimal_time_line_many_no_direction_at_model ↔
    obligation_optimal_time_line_many_no_direction (M := model_line_many_no_direction) (hassumptions := model_line_many_no_direction_assumptions) :=
  Iff.rfl

end Claims.hybrid_maintenance
