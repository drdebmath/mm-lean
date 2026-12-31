module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LineOblivious

@[expose] public section

/-!
# The rows of the variant `line_oblivious` of the family `symmetric-rendezvous-search`, bound to its model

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
open MobilityMatters.Survey.SymmetricRendezvousSearch.LineOblivious

/-- `obligation_Georgiou2026Symmetric_line_oblivious_0` at the variant's model `model_line_oblivious`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Georgiou2026Symmetric_line_oblivious_0_at_model : Prop :=
  obligation_Georgiou2026Symmetric_line_oblivious_0 (M := model_line_oblivious) (hassumptions := model_line_oblivious_assumptions)

theorem obligation_Georgiou2026Symmetric_line_oblivious_0_at_model_iff : obligation_Georgiou2026Symmetric_line_oblivious_0_at_model ↔
    obligation_Georgiou2026Symmetric_line_oblivious_0 (M := model_line_oblivious) (hassumptions := model_line_oblivious_assumptions) :=
  Iff.rfl

end Claims.symmetric_rendezvous_search
