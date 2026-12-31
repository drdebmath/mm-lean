module

public import MobilityMatters.Survey.MovingTargetSearch.Models.Assumptions.LineTwoF2fTowardDistance

@[expose] public section

/-!
# The rows of the variant `line_two_f2f_toward_distance` of the family `moving-target-search`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.moving_target_search

open MobilityMatters.Formalization
open MobilityMatters.Survey.MovingTargetSearch.Models

/-- `obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0` at the variant's model `model_line_two_f2f_toward_distance`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0_at_model : Prop :=
  obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0 (M := model_line_two_f2f_toward_distance) (hassumptions := model_line_two_f2f_toward_distance_assumptions)

theorem obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0_at_model_iff : obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0_at_model ↔
    obligation_Jawhar2026Linear_line_two_f2f_toward_distance_0 (M := model_line_two_f2f_toward_distance) (hassumptions := model_line_two_f2f_toward_distance_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0` at the variant's model `model_line_two_f2f_toward_distance`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0_at_model : Prop :=
  obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0 (M := model_line_two_f2f_toward_distance) (hassumptions := model_line_two_f2f_toward_distance_assumptions)

theorem obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0_at_model_iff : obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0_at_model ↔
    obligation_lb_Jawhar2026Linear_line_two_f2f_toward_distance_0 (M := model_line_two_f2f_toward_distance) (hassumptions := model_line_two_f2f_toward_distance_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_line_two_f2f_toward_distance` at the variant's model `model_line_two_f2f_toward_distance`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_line_two_f2f_toward_distance_at_model : Prop :=
  obligation_optimal_time_line_two_f2f_toward_distance (M := model_line_two_f2f_toward_distance) (hassumptions := model_line_two_f2f_toward_distance_assumptions)

theorem obligation_optimal_time_line_two_f2f_toward_distance_at_model_iff : obligation_optimal_time_line_two_f2f_toward_distance_at_model ↔
    obligation_optimal_time_line_two_f2f_toward_distance (M := model_line_two_f2f_toward_distance) (hassumptions := model_line_two_f2f_toward_distance_assumptions) :=
  Iff.rfl

end Claims.moving_target_search
