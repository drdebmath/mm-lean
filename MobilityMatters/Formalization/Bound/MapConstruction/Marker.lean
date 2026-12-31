module

public import MobilityMatters.Survey.MapConstruction.Marker

@[expose] public section

/-!
# The rows of the variant `marker` of the family `map-construction`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.map_construction

open MobilityMatters.Formalization
open MobilityMatters.Survey.MapConstruction

/-- `obligation_Dudek1991Robotic_marker_0` at the variant's model `model_marker`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dudek1991Robotic_marker_0_at_model : Prop :=
  obligation_Dudek1991Robotic_marker_0 (M := model_marker) (hassumptions := model_marker_assumptions)

theorem obligation_Dudek1991Robotic_marker_0_at_model_iff : obligation_Dudek1991Robotic_marker_0_at_model ↔
    obligation_Dudek1991Robotic_marker_0 (M := model_marker) (hassumptions := model_marker_assumptions) :=
  Iff.rfl

end Claims.map_construction
