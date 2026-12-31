module

public import MobilityMatters.Survey.MapConstruction.Single

@[expose] public section

/-!
# The rows of the variant `single` of the family `map-construction`, bound to its model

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
open MobilityMatters.Survey.MapConstruction.Single

/-- `obligation_Chalopin2010Map_single_2` at the reviewed model `model_single_marked`: a proof counts for the row only with this statement (`accept.py`).  The start is marked ([Chalopin2010Map] Section 4, p. 128). -/
def obligation_Chalopin2010Map_single_2_at_model : Prop :=
  obligation_Chalopin2010Map_single_2 (M := model_single_marked) (hassumptions := model_single_marked_assumptions)

theorem obligation_Chalopin2010Map_single_2_at_model_iff : obligation_Chalopin2010Map_single_2_at_model ↔
    obligation_Chalopin2010Map_single_2 (M := model_single_marked) (hassumptions := model_single_marked_assumptions) :=
  Iff.rfl

end Claims.map_construction
