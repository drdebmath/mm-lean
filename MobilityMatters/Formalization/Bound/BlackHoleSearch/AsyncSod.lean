module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.AsyncSod

@[expose] public section

/-!
# The rows of the variant `async_sod` of the family `black-hole-search`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.black_hole_search

open MobilityMatters.Formalization
open MobilityMatters.Survey.BlackHoleSearch.Models

/-- `obligation_Dobrev2006Searching_async_sod_0` at the variant's model `model_async_sod`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dobrev2006Searching_async_sod_0_at_model : Prop :=
  obligation_Dobrev2006Searching_async_sod_0 (M := model_async_sod) (hassumptions := model_async_sod_assumptions)

theorem obligation_Dobrev2006Searching_async_sod_0_at_model_iff : obligation_Dobrev2006Searching_async_sod_0_at_model ↔
    obligation_Dobrev2006Searching_async_sod_0 (M := model_async_sod) (hassumptions := model_async_sod_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dobrev2006Searching_async_sod_0` at the variant's model `model_async_sod`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dobrev2006Searching_async_sod_0_at_model : Prop :=
  obligation_lb_Dobrev2006Searching_async_sod_0 (M := model_async_sod) (hassumptions := model_async_sod_assumptions)

theorem obligation_lb_Dobrev2006Searching_async_sod_0_at_model_iff : obligation_lb_Dobrev2006Searching_async_sod_0_at_model ↔
    obligation_lb_Dobrev2006Searching_async_sod_0 (M := model_async_sod) (hassumptions := model_async_sod_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_async_sod` at the variant's model `model_async_sod`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_async_sod_at_model : Prop :=
  obligation_optimal_agents_async_sod (M := model_async_sod) (hassumptions := model_async_sod_assumptions)

theorem obligation_optimal_agents_async_sod_at_model_iff : obligation_optimal_agents_async_sod_at_model ↔
    obligation_optimal_agents_async_sod (M := model_async_sod) (hassumptions := model_async_sod_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_async_sod_upper` at the variant's model `model_async_sod`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_async_sod_upper_at_model : Prop :=
  obligation_optimal_time_async_sod_upper (M := model_async_sod) (hassumptions := model_async_sod_assumptions)

theorem obligation_optimal_time_async_sod_upper_at_model_iff : obligation_optimal_time_async_sod_upper_at_model ↔
    obligation_optimal_time_async_sod_upper (M := model_async_sod) (hassumptions := model_async_sod_assumptions) :=
  Iff.rfl

end Claims.black_hole_search
