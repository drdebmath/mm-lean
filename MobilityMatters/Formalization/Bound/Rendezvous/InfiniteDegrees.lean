module

public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.InfiniteDegrees

@[expose] public section

/-!
# The rows of the variant `infinite_degrees` of the family `rendezvous`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.rendezvous

open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models

/-- `obligation_Pattanayak2024Treasure_infinite_degrees_0` at the variant's model `model_infinite_degrees`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pattanayak2024Treasure_infinite_degrees_0_at_model : Prop :=
  obligation_Pattanayak2024Treasure_infinite_degrees_0 (M := model_infinite_degrees) (hassumptions := model_infinite_degrees_assumptions)

theorem obligation_Pattanayak2024Treasure_infinite_degrees_0_at_model_iff : obligation_Pattanayak2024Treasure_infinite_degrees_0_at_model ↔
    obligation_Pattanayak2024Treasure_infinite_degrees_0 (M := model_infinite_degrees) (hassumptions := model_infinite_degrees_assumptions) :=
  Iff.rfl

/-- `obligation_Pattanayak2024Treasure_infinite_degrees_0` at the generated sibling `model_infinite_degrees_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pattanayak2024Treasure_infinite_degrees_0_at_model_infinite_degrees_bounded_labels : Prop :=
  obligation_Pattanayak2024Treasure_infinite_degrees_0 (M := model_infinite_degrees_bounded_labels) (hassumptions := model_infinite_degrees_bounded_labels_assumptions)

theorem obligation_Pattanayak2024Treasure_infinite_degrees_0_at_model_infinite_degrees_bounded_labels_iff : obligation_Pattanayak2024Treasure_infinite_degrees_0_at_model_infinite_degrees_bounded_labels ↔
    obligation_Pattanayak2024Treasure_infinite_degrees_0 (M := model_infinite_degrees_bounded_labels) (hassumptions := model_infinite_degrees_bounded_labels_assumptions) :=
  Iff.rfl

end Claims.rendezvous
