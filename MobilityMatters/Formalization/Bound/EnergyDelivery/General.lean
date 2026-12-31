module

public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.General

@[expose] public section

/-!
# The rows of the variant `general` of the family `energy-delivery`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.energy_delivery

open MobilityMatters.Formalization
open MobilityMatters.Survey.EnergyDelivery.Models

/-- `obligation_Chalopin2013Data_general_0` at the variant's model `model_general`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Chalopin2013Data_general_0_at_model : Prop :=
  obligation_Chalopin2013Data_general_0 (M := model_general) (hassumptions := model_general_assumptions)

theorem obligation_Chalopin2013Data_general_0_at_model_iff : obligation_Chalopin2013Data_general_0_at_model ↔
    obligation_Chalopin2013Data_general_0 (M := model_general) (hassumptions := model_general_assumptions) :=
  Iff.rfl

/-- `obligation_Bartschi2020Collaborative_general_1` at the variant's model `model_general`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bartschi2020Collaborative_general_1_at_model : Prop :=
  obligation_Bartschi2020Collaborative_general_1 (M := model_general) (hassumptions := model_general_assumptions)

theorem obligation_Bartschi2020Collaborative_general_1_at_model_iff : obligation_Bartschi2020Collaborative_general_1_at_model ↔
    obligation_Bartschi2020Collaborative_general_1 (M := model_general) (hassumptions := model_general_assumptions) :=
  Iff.rfl

end Claims.energy_delivery
