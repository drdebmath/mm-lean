module

public import MobilityMatters.Survey.Scattering.Models.Assumptions.SsyncRandomized

@[expose] public section

/-!
# The rows of the variant `ssync_randomized` of the family `scattering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.scattering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Scattering.Models

/-- `obligation_Dieudonne2009Scatter_ssync_randomized_0` at the variant's model `model_ssync_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model : Prop :=
  obligation_Dieudonne2009Scatter_ssync_randomized_0 (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions)

theorem obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model_iff : obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model ↔
    obligation_Dieudonne2009Scatter_ssync_randomized_0 (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions) :=
  Iff.rfl

/-- `obligation_Clement2010Cost_ssync_randomized_1` at the variant's model `model_ssync_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Clement2010Cost_ssync_randomized_1_at_model : Prop :=
  obligation_Clement2010Cost_ssync_randomized_1 (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions)

theorem obligation_Clement2010Cost_ssync_randomized_1_at_model_iff : obligation_Clement2010Cost_ssync_randomized_1_at_model ↔
    obligation_Clement2010Cost_ssync_randomized_1 (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dieudonne2009Scatter_ssync_randomized_0` at the variant's model `model_ssync_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_at_model : Prop :=
  obligation_lb_Dieudonne2009Scatter_ssync_randomized_0 (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions)

theorem obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_at_model_iff : obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_at_model ↔
    obligation_lb_Dieudonne2009Scatter_ssync_randomized_0 (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_ssync_randomized` at the variant's model `model_ssync_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_ssync_randomized_at_model : Prop :=
  obligation_optimal_colours_ssync_randomized (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions)

theorem obligation_optimal_colours_ssync_randomized_at_model_iff : obligation_optimal_colours_ssync_randomized_at_model ↔
    obligation_optimal_colours_ssync_randomized (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_ssync_randomized_upper` at the variant's model `model_ssync_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_ssync_randomized_upper_at_model : Prop :=
  obligation_optimal_time_ssync_randomized_upper (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions)

theorem obligation_optimal_time_ssync_randomized_upper_at_model_iff : obligation_optimal_time_ssync_randomized_upper_at_model ↔
    obligation_optimal_time_ssync_randomized_upper (M := model_ssync_randomized) (hassumptions := model_ssync_randomized_assumptions) :=
  Iff.rfl

end Claims.scattering
