module

public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.LightsAsyncOneAxis

@[expose] public section

/-!
# The rows of the variant `lights_async_one_axis` of the family `mutual-visibility`, bound to its model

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

/-- `obligation_DiLuna2017Mutual_lights_async_one_axis_0` at the variant's model `model_lights_async_one_axis`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DiLuna2017Mutual_lights_async_one_axis_0_at_model : Prop :=
  obligation_DiLuna2017Mutual_lights_async_one_axis_0 (M := model_lights_async_one_axis) (hassumptions := model_lights_async_one_axis_assumptions)

theorem obligation_DiLuna2017Mutual_lights_async_one_axis_0_at_model_iff : obligation_DiLuna2017Mutual_lights_async_one_axis_0_at_model ↔
    obligation_DiLuna2017Mutual_lights_async_one_axis_0 (M := model_lights_async_one_axis) (hassumptions := model_lights_async_one_axis_assumptions) :=
  Iff.rfl

/-- `obligation_Sharma2015Optimal_lights_async_one_axis_1` at the variant's model `model_lights_async_one_axis`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Sharma2015Optimal_lights_async_one_axis_1_at_model : Prop :=
  obligation_Sharma2015Optimal_lights_async_one_axis_1 (M := model_lights_async_one_axis) (hassumptions := model_lights_async_one_axis_assumptions)

theorem obligation_Sharma2015Optimal_lights_async_one_axis_1_at_model_iff : obligation_Sharma2015Optimal_lights_async_one_axis_1_at_model ↔
    obligation_Sharma2015Optimal_lights_async_one_axis_1 (M := model_lights_async_one_axis) (hassumptions := model_lights_async_one_axis_assumptions) :=
  Iff.rfl

/-- `obligation_Poudel2021FaultTolerant_lights_async_one_axis_2` at the variant's model `model_lights_async_one_axis`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Poudel2021FaultTolerant_lights_async_one_axis_2_at_model : Prop :=
  obligation_Poudel2021FaultTolerant_lights_async_one_axis_2 (M := model_lights_async_one_axis) (hassumptions := model_lights_async_one_axis_assumptions)

theorem obligation_Poudel2021FaultTolerant_lights_async_one_axis_2_at_model_iff : obligation_Poudel2021FaultTolerant_lights_async_one_axis_2_at_model ↔
    obligation_Poudel2021FaultTolerant_lights_async_one_axis_2 (M := model_lights_async_one_axis) (hassumptions := model_lights_async_one_axis_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_lights_async_one_axis_upper` at the variant's model `model_lights_async_one_axis`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_lights_async_one_axis_upper_at_model : Prop :=
  obligation_optimal_colours_lights_async_one_axis_upper (M := model_lights_async_one_axis) (hassumptions := model_lights_async_one_axis_assumptions)

theorem obligation_optimal_colours_lights_async_one_axis_upper_at_model_iff : obligation_optimal_colours_lights_async_one_axis_upper_at_model ↔
    obligation_optimal_colours_lights_async_one_axis_upper (M := model_lights_async_one_axis) (hassumptions := model_lights_async_one_axis_assumptions) :=
  Iff.rfl

end Claims.mutual_visibility
