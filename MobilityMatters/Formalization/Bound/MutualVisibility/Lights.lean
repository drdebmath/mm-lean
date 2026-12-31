module

public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.Lights

@[expose] public section

/-!
# The rows of the variant `lights` of the family `mutual-visibility`, bound to its model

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

/-- `obligation_DiLuna2017Mutual_lights_0` at the variant's model `model_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DiLuna2017Mutual_lights_0_at_model : Prop :=
  obligation_DiLuna2017Mutual_lights_0 (M := model_lights) (hassumptions := model_lights_assumptions)

theorem obligation_DiLuna2017Mutual_lights_0_at_model_iff : obligation_DiLuna2017Mutual_lights_0_at_model ↔
    obligation_DiLuna2017Mutual_lights_0 (M := model_lights) (hassumptions := model_lights_assumptions) :=
  Iff.rfl

/-- `obligation_Sharma2016Complete_lights_1` at the variant's model `model_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Sharma2016Complete_lights_1_at_model : Prop :=
  obligation_Sharma2016Complete_lights_1 (M := model_lights) (hassumptions := model_lights_assumptions)

theorem obligation_Sharma2016Complete_lights_1_at_model_iff : obligation_Sharma2016Complete_lights_1_at_model ↔
    obligation_Sharma2016Complete_lights_1 (M := model_lights) (hassumptions := model_lights_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_lights_upper` at the variant's model `model_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_lights_upper_at_model : Prop :=
  obligation_optimal_colours_lights_upper (M := model_lights) (hassumptions := model_lights_assumptions)

theorem obligation_optimal_colours_lights_upper_at_model_iff : obligation_optimal_colours_lights_upper_at_model ↔
    obligation_optimal_colours_lights_upper (M := model_lights) (hassumptions := model_lights_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_lights_upper` at the variant's model `model_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_lights_upper_at_model : Prop :=
  obligation_optimal_time_lights_upper (M := model_lights) (hassumptions := model_lights_assumptions)

theorem obligation_optimal_time_lights_upper_at_model_iff : obligation_optimal_time_lights_upper_at_model ↔
    obligation_optimal_time_lights_upper (M := model_lights) (hassumptions := model_lights_assumptions) :=
  Iff.rfl

end Claims.mutual_visibility
