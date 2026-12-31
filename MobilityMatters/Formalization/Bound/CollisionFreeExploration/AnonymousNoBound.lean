module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.AnonymousNoBound

@[expose] public section

/-!
# The rows of the variant `anonymous_no_bound` of the family `collision-free-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.collision_free_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-- `obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0` at the variant's model `model_anonymous_no_bound`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0_at_model : Prop :=
  obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0 (M := model_anonymous_no_bound) (hassumptions := model_anonymous_no_bound_assumptions)

theorem obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0_at_model_iff : obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0_at_model ↔
    obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0 (M := model_anonymous_no_bound) (hassumptions := model_anonymous_no_bound_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_anonymous_no_bound` at the variant's model `model_anonymous_no_bound`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_anonymous_no_bound_at_model : Prop :=
  obligation_optimal_colours_anonymous_no_bound (M := model_anonymous_no_bound) (hassumptions := model_anonymous_no_bound_assumptions)

theorem obligation_optimal_colours_anonymous_no_bound_at_model_iff : obligation_optimal_colours_anonymous_no_bound_at_model ↔
    obligation_optimal_colours_anonymous_no_bound (M := model_anonymous_no_bound) (hassumptions := model_anonymous_no_bound_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_anonymous_no_bound` at the variant's model `model_anonymous_no_bound`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_anonymous_no_bound_at_model : Prop :=
  obligation_optimal_time_anonymous_no_bound (M := model_anonymous_no_bound) (hassumptions := model_anonymous_no_bound_assumptions)

theorem obligation_optimal_time_anonymous_no_bound_at_model_iff : obligation_optimal_time_anonymous_no_bound_at_model ↔
    obligation_optimal_time_anonymous_no_bound (M := model_anonymous_no_bound) (hassumptions := model_anonymous_no_bound_assumptions) :=
  Iff.rfl

end Claims.collision_free_exploration
