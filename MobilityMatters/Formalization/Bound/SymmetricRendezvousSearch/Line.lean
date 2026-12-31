module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LineModel

@[expose] public section

/-!
# The rows of the variant `line` of the family `symmetric-rendezvous-search`, bound to its model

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
open MobilityMatters.Survey.SymmetricRendezvousSearch.Line

/-- `obligation_Han2008Improved_line_0` at the variant's model `model_line`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Han2008Improved_line_0_at_model : Prop :=
  obligation_Han2008Improved_line_0 (M := model_line) (hassumptions := model_line_assumptions)

theorem obligation_Han2008Improved_line_0_at_model_iff : obligation_Han2008Improved_line_0_at_model ↔
    obligation_Han2008Improved_line_0 (M := model_line) (hassumptions := model_line_assumptions) :=
  Iff.rfl

/-- `obligation_Alpern2026Line_line_1` at the variant's model `model_line`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Alpern2026Line_line_1_at_model : Prop :=
  obligation_Alpern2026Line_line_1 (M := model_line) (hassumptions := model_line_assumptions)

theorem obligation_Alpern2026Line_line_1_at_model_iff : obligation_Alpern2026Line_line_1_at_model ↔
    obligation_Alpern2026Line_line_1 (M := model_line) (hassumptions := model_line_assumptions) :=
  Iff.rfl

/-- `obligation_Georgiou2026New_line_2` at the variant's model `model_line`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Georgiou2026New_line_2_at_model : Prop :=
  obligation_Georgiou2026New_line_2 (M := model_line) (hassumptions := model_line_assumptions)

theorem obligation_Georgiou2026New_line_2_at_model_iff : obligation_Georgiou2026New_line_2_at_model ↔
    obligation_Georgiou2026New_line_2 (M := model_line) (hassumptions := model_line_assumptions) :=
  Iff.rfl

end Claims.symmetric_rendezvous_search
