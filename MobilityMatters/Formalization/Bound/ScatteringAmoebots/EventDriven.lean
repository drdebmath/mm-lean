module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Assumptions.EventDriven

@[expose] public section

/-!
# The rows of the variant `event_driven` of the family `scattering-amoebots`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.scattering_amoebots

open MobilityMatters.Formalization
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-- `obligation_Navarra2025Scattering_event_driven_0` at the variant's model `model_event_driven`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Navarra2025Scattering_event_driven_0_at_model : Prop :=
  obligation_Navarra2025Scattering_event_driven_0 (M := model_event_driven) (hassumptions := model_event_driven_assumptions)

theorem obligation_Navarra2025Scattering_event_driven_0_at_model_iff : obligation_Navarra2025Scattering_event_driven_0_at_model ↔
    obligation_Navarra2025Scattering_event_driven_0 (M := model_event_driven) (hassumptions := model_event_driven_assumptions) :=
  Iff.rfl

end Claims.scattering_amoebots
