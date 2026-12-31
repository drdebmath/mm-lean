module

public import MobilityMatters.Survey.Gathering.LightsMobilityOpaqueModel

@[expose] public section

/-!
# The rows of the variant `lights_mobility_opaque` of the family `gathering`, bound to its model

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

/-- `obligation_Pramanick2025Mobility_lights_mobility_opaque_0` at the variant's model `model_lights_mobility_opaque`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pramanick2025Mobility_lights_mobility_opaque_0_at_model : Prop :=
  obligation_Pramanick2025Mobility_lights_mobility_opaque_0 (M := model_lights_mobility_opaque) (hassumptions := model_lights_mobility_opaque_assumptions)

theorem obligation_Pramanick2025Mobility_lights_mobility_opaque_0_at_model_iff : obligation_Pramanick2025Mobility_lights_mobility_opaque_0_at_model ↔
    obligation_Pramanick2025Mobility_lights_mobility_opaque_0 (M := model_lights_mobility_opaque) (hassumptions := model_lights_mobility_opaque_assumptions) :=
  Iff.rfl

/-- `obligation_Pramanick2025Mobility_lights_mobility_opaque_1` at the variant's model `model_lights_mobility_opaque`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pramanick2025Mobility_lights_mobility_opaque_1_at_model : Prop :=
  obligation_Pramanick2025Mobility_lights_mobility_opaque_1 (M := model_lights_mobility_opaque) (hassumptions := model_lights_mobility_opaque_assumptions)

theorem obligation_Pramanick2025Mobility_lights_mobility_opaque_1_at_model_iff : obligation_Pramanick2025Mobility_lights_mobility_opaque_1_at_model ↔
    obligation_Pramanick2025Mobility_lights_mobility_opaque_1 (M := model_lights_mobility_opaque) (hassumptions := model_lights_mobility_opaque_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0` at the variant's model `model_lights_mobility_opaque`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0_at_model : Prop :=
  obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0 (M := model_lights_mobility_opaque) (hassumptions := model_lights_mobility_opaque_assumptions)

theorem obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0_at_model_iff : obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0_at_model ↔
    obligation_lb_Pramanick2025Mobility_lights_mobility_opaque_0 (M := model_lights_mobility_opaque) (hassumptions := model_lights_mobility_opaque_assumptions) :=
  Iff.rfl

end Claims.gathering
