module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.CircleModel

@[expose] public section

/-!
# The rows of the variant `circle` of the family `symmetric-rendezvous-search`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.symmetric_rendezvous_search

open MobilityMatters.Formalization
open MobilityMatters.Survey.SymmetricRendezvousSearch.Circle

/-- `obligation_Du2026Circle_circle_0` at the variant's model `model_circle`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Du2026Circle_circle_0_at_model : Prop :=
  obligation_Du2026Circle_circle_0 (M := model_circle) (hassumptions := model_circle_assumptions)

theorem obligation_Du2026Circle_circle_0_at_model_iff : obligation_Du2026Circle_circle_0_at_model ↔
    obligation_Du2026Circle_circle_0 (M := model_circle) (hassumptions := model_circle_assumptions) :=
  Iff.rfl

end Claims.symmetric_rendezvous_search
