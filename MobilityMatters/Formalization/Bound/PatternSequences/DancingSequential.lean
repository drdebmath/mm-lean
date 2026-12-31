module

public import MobilityMatters.Survey.PatternSequences.DancingSequentialModel

@[expose] public section

/-!
# The rows of the variant `dancing_sequential` of the family `pattern-sequences`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.pattern_sequences

open MobilityMatters.Formalization
open MobilityMatters.Survey.PatternSequences.DancingSequentialModel

/-- `obligation_Feletti2026Dancing_dancing_sequential_0` at the variant's model `model_dancing_sequential`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Feletti2026Dancing_dancing_sequential_0_at_model : Prop :=
  obligation_Feletti2026Dancing_dancing_sequential_0 (M := model_dancing_sequential) (hassumptions := model_dancing_sequential_assumptions)

theorem obligation_Feletti2026Dancing_dancing_sequential_0_at_model_iff : obligation_Feletti2026Dancing_dancing_sequential_0_at_model ↔
    obligation_Feletti2026Dancing_dancing_sequential_0 (M := model_dancing_sequential) (hassumptions := model_dancing_sequential_assumptions) :=
  Iff.rfl

end Claims.pattern_sequences
