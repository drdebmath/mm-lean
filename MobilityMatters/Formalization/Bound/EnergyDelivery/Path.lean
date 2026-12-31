module

public import MobilityMatters.Survey.EnergyDelivery.Models.Assumptions.Path

@[expose] public section

/-!
# The rows of the variant `path` of the family `energy-delivery`, bound to its model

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

/-- `obligation_Chalopin2014Line_path_0` at the variant's model `model_path`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Chalopin2014Line_path_0_at_model : Prop :=
  obligation_Chalopin2014Line_path_0 (M := model_path) (hassumptions := model_path_assumptions)

theorem obligation_Chalopin2014Line_path_0_at_model_iff : obligation_Chalopin2014Line_path_0_at_model ↔
    obligation_Chalopin2014Line_path_0 (M := model_path) (hassumptions := model_path_assumptions) :=
  Iff.rfl

end Claims.energy_delivery
