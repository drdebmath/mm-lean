module

public import MobilityMatters.Survey.UniversalPatternFormation.Models.Assumptions.Sequential

@[expose] public section

/-!
# The rows of the variant `sequential` of the family `universal-pattern-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.universal_pattern_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniversalPatternFormation.Models

/-- `obligation_Flocchini2026Universal_sequential_0` at the variant's model `model_sequential`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Flocchini2026Universal_sequential_0_at_model : Prop :=
  obligation_Flocchini2026Universal_sequential_0 (M := model_sequential) (hassumptions := model_sequential_assumptions)

theorem obligation_Flocchini2026Universal_sequential_0_at_model_iff : obligation_Flocchini2026Universal_sequential_0_at_model ↔
    obligation_Flocchini2026Universal_sequential_0 (M := model_sequential) (hassumptions := model_sequential_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_sequential` at the variant's model `model_sequential`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_sequential_at_model : Prop :=
  obligation_optimal_colours_sequential (M := model_sequential) (hassumptions := model_sequential_assumptions)

theorem obligation_optimal_colours_sequential_at_model_iff : obligation_optimal_colours_sequential_at_model ↔
    obligation_optimal_colours_sequential (M := model_sequential) (hassumptions := model_sequential_assumptions) :=
  Iff.rfl

end Claims.universal_pattern_formation
