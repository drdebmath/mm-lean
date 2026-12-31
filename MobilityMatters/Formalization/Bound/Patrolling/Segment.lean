module

public import MobilityMatters.Survey.Patrolling.Models.Assumptions.Segment

@[expose] public section

/-!
# The rows of the variant `segment` of the family `patrolling`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.patrolling

open MobilityMatters.Formalization
open MobilityMatters.Survey.Patrolling.Models

/-- `obligation_Czyzowicz2011Patrolling_segment_0` at the variant's model `model_segment`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2011Patrolling_segment_0_at_model : Prop :=
  obligation_Czyzowicz2011Patrolling_segment_0 (M := model_segment) (hassumptions := model_segment_assumptions)

theorem obligation_Czyzowicz2011Patrolling_segment_0_at_model_iff : obligation_Czyzowicz2011Patrolling_segment_0_at_model ↔
    obligation_Czyzowicz2011Patrolling_segment_0 (M := model_segment) (hassumptions := model_segment_assumptions) :=
  Iff.rfl

/-- `obligation_Kawamura2015Fence_segment_1` at the variant's model `model_segment`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kawamura2015Fence_segment_1_at_model : Prop :=
  obligation_Kawamura2015Fence_segment_1 (M := model_segment) (hassumptions := model_segment_assumptions)

theorem obligation_Kawamura2015Fence_segment_1_at_model_iff : obligation_Kawamura2015Fence_segment_1_at_model ↔
    obligation_Kawamura2015Fence_segment_1 (M := model_segment) (hassumptions := model_segment_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Haeupler2019Optimal_segment_1` at the variant's model `model_segment`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Haeupler2019Optimal_segment_1_at_model : Prop :=
  obligation_lb_Haeupler2019Optimal_segment_1 (M := model_segment) (hassumptions := model_segment_assumptions)

theorem obligation_lb_Haeupler2019Optimal_segment_1_at_model_iff : obligation_lb_Haeupler2019Optimal_segment_1_at_model ↔
    obligation_lb_Haeupler2019Optimal_segment_1 (M := model_segment) (hassumptions := model_segment_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_segment` at the variant's model `model_segment`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_segment_at_model : Prop :=
  obligation_optimal_time_segment (M := model_segment) (hassumptions := model_segment_assumptions)

theorem obligation_optimal_time_segment_at_model_iff : obligation_optimal_time_segment_at_model ↔
    obligation_optimal_time_segment (M := model_segment) (hassumptions := model_segment_assumptions) :=
  Iff.rfl

end Claims.patrolling
