module

public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsAsyncTime

@[expose] public section

/-!
# The rows of the variant `lights_async_time` of the family `mutual-visibility`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.mutual_visibility

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- `obligation_DiLuna2017Mutual_lights_async_time_0` at the variant's model `model_lights_async_time`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DiLuna2017Mutual_lights_async_time_0_at_model : Prop :=
  obligation_DiLuna2017Mutual_lights_async_time_0 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions)

theorem obligation_DiLuna2017Mutual_lights_async_time_0_at_model_iff : obligation_DiLuna2017Mutual_lights_async_time_0_at_model ↔
    obligation_DiLuna2017Mutual_lights_async_time_0 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions) :=
  Iff.rfl

/-- `obligation_Sharma2015Optimal_lights_async_time_1` at the variant's model `model_lights_async_time`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Sharma2015Optimal_lights_async_time_1_at_model : Prop :=
  obligation_Sharma2015Optimal_lights_async_time_1 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions)

theorem obligation_Sharma2015Optimal_lights_async_time_1_at_model_iff : obligation_Sharma2015Optimal_lights_async_time_1_at_model ↔
    obligation_Sharma2015Optimal_lights_async_time_1 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions) :=
  Iff.rfl

/-- `obligation_Sharma2017Logarithmic_lights_async_time_2` at the variant's model `model_lights_async_time`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Sharma2017Logarithmic_lights_async_time_2_at_model : Prop :=
  obligation_Sharma2017Logarithmic_lights_async_time_2 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions)

theorem obligation_Sharma2017Logarithmic_lights_async_time_2_at_model_iff : obligation_Sharma2017Logarithmic_lights_async_time_2_at_model ↔
    obligation_Sharma2017Logarithmic_lights_async_time_2 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions) :=
  Iff.rfl

/-- `obligation_Sharma2021Constant_lights_async_time_3` at the variant's model `model_lights_async_time`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Sharma2021Constant_lights_async_time_3_at_model : Prop :=
  obligation_Sharma2021Constant_lights_async_time_3 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions)

theorem obligation_Sharma2021Constant_lights_async_time_3_at_model_iff : obligation_Sharma2021Constant_lights_async_time_3_at_model ↔
    obligation_Sharma2021Constant_lights_async_time_3 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Sharma2021Constant_lights_async_time_1` at the variant's model `model_lights_async_time`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Sharma2021Constant_lights_async_time_1_at_model : Prop :=
  obligation_lb_Sharma2021Constant_lights_async_time_1 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions)

theorem obligation_lb_Sharma2021Constant_lights_async_time_1_at_model_iff : obligation_lb_Sharma2021Constant_lights_async_time_1_at_model ↔
    obligation_lb_Sharma2021Constant_lights_async_time_1 (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_lights_async_time_upper` at the variant's model `model_lights_async_time`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_lights_async_time_upper_at_model : Prop :=
  obligation_optimal_colours_lights_async_time_upper (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions)

theorem obligation_optimal_colours_lights_async_time_upper_at_model_iff : obligation_optimal_colours_lights_async_time_upper_at_model ↔
    obligation_optimal_colours_lights_async_time_upper (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_lights_async_time` at the variant's model `model_lights_async_time`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_lights_async_time_at_model : Prop :=
  obligation_optimal_time_lights_async_time (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions)

theorem obligation_optimal_time_lights_async_time_at_model_iff : obligation_optimal_time_lights_async_time_at_model ↔
    obligation_optimal_time_lights_async_time (M := model_lights_async_time) (hassumptions := model_lights_async_time_assumptions) :=
  Iff.rfl

end Claims.mutual_visibility
