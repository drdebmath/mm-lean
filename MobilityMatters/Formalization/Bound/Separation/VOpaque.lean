module

public import MobilityMatters.Survey.Separation.OpaqueModel

@[expose] public section

/-!
# The rows of the variant `v_opaque` of the family `separation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.separation

open MobilityMatters.Formalization
open MobilityMatters.Survey.Separation.OpaqueModel

/-- `obligation_Pyati2026Separation_v_opaque_0` at the variant's model `model_v_opaque`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pyati2026Separation_v_opaque_0_at_model : Prop :=
  obligation_Pyati2026Separation_v_opaque_0 (M := model_v_opaque) (hassumptions := model_v_opaque_assumptions)

theorem obligation_Pyati2026Separation_v_opaque_0_at_model_iff : obligation_Pyati2026Separation_v_opaque_0_at_model ↔
    obligation_Pyati2026Separation_v_opaque_0 (M := model_v_opaque) (hassumptions := model_v_opaque_assumptions) :=
  Iff.rfl

end Claims.separation
