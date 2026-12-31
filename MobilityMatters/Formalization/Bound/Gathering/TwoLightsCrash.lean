module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoLightsCrash

@[expose] public section

/-!
# The rows of the variant `two_lights_crash` of the family `gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- `obligation_lb_Bramas2023Indulgent_two_lights_crash_0` at the variant's model `model_two_lights_crash`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bramas2023Indulgent_two_lights_crash_0_at_model : Prop :=
  obligation_lb_Bramas2023Indulgent_two_lights_crash_0 (M := model_two_lights_crash) (hassumptions := model_two_lights_crash_assumptions)

theorem obligation_lb_Bramas2023Indulgent_two_lights_crash_0_at_model_iff : obligation_lb_Bramas2023Indulgent_two_lights_crash_0_at_model ↔
    obligation_lb_Bramas2023Indulgent_two_lights_crash_0 (M := model_two_lights_crash) (hassumptions := model_two_lights_crash_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_two_lights_crash` at the variant's model `model_two_lights_crash`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_two_lights_crash_at_model : Prop :=
  obligation_optimal_colours_two_lights_crash (M := model_two_lights_crash) (hassumptions := model_two_lights_crash_assumptions)

theorem obligation_optimal_colours_two_lights_crash_at_model_iff : obligation_optimal_colours_two_lights_crash_at_model ↔
    obligation_optimal_colours_two_lights_crash (M := model_two_lights_crash) (hassumptions := model_two_lights_crash_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_two_lights_crash` at the variant's model `model_two_lights_crash`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_two_lights_crash_at_model : Prop :=
  obligation_optimal_time_two_lights_crash (M := model_two_lights_crash) (hassumptions := model_two_lights_crash_assumptions)

theorem obligation_optimal_time_two_lights_crash_at_model_iff : obligation_optimal_time_two_lights_crash_at_model ↔
    obligation_optimal_time_two_lights_crash (M := model_two_lights_crash) (hassumptions := model_two_lights_crash_assumptions) :=
  Iff.rfl

end Claims.gathering
