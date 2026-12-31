module

public import MobilityMatters.Survey.TreasureHunt.LinePebblesBinding

@[expose] public section

/-!
# The rows of the variant `line_pebbles` of the family `treasure-hunt`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.treasure_hunt

open MobilityMatters.Formalization
open MobilityMatters.Survey.TreasureHunt.LinePebblesBinding

/-- `obligation_Dobrev2026Pebbles_line_pebbles_0` at the variant's model `model_line_pebbles`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dobrev2026Pebbles_line_pebbles_0_at_model : Prop :=
  obligation_Dobrev2026Pebbles_line_pebbles_0 (M := model_line_pebbles) (hassumptions := model_line_pebbles_assumptions)

theorem obligation_Dobrev2026Pebbles_line_pebbles_0_at_model_iff : obligation_Dobrev2026Pebbles_line_pebbles_0_at_model ↔
    obligation_Dobrev2026Pebbles_line_pebbles_0 (M := model_line_pebbles) (hassumptions := model_line_pebbles_assumptions) :=
  Iff.rfl

/-- `obligation_Dobrev2026Pebbles_line_pebbles_1` at the variant's model `model_line_pebbles`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dobrev2026Pebbles_line_pebbles_1_at_model : Prop :=
  obligation_Dobrev2026Pebbles_line_pebbles_1 (M := model_line_pebbles) (hassumptions := model_line_pebbles_assumptions)
    (states := LineAlgo.K)

theorem obligation_Dobrev2026Pebbles_line_pebbles_1_at_model_iff : obligation_Dobrev2026Pebbles_line_pebbles_1_at_model ↔
    obligation_Dobrev2026Pebbles_line_pebbles_1 (M := model_line_pebbles) (hassumptions := model_line_pebbles_assumptions)
    (states := LineAlgo.K) :=
  Iff.rfl

end Claims.treasure_hunt
