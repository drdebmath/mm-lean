module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsModel

@[expose] public section

/-!
# The rows of the variant `locations` of the family `symmetric-rendezvous-search`, bound to its model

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
open MobilityMatters.Survey.SymmetricRendezvousSearch.Locations

/-- `obligation_Anderson1990Rendezvous_locations_0` at the variant's model `model_locations`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Anderson1990Rendezvous_locations_0_at_model : Prop :=
  obligation_Anderson1990Rendezvous_locations_0 (M := model_locations) (hassumptions := model_locations_assumptions)

theorem obligation_Anderson1990Rendezvous_locations_0_at_model_iff : obligation_Anderson1990Rendezvous_locations_0_at_model ↔
    obligation_Anderson1990Rendezvous_locations_0 (M := model_locations) (hassumptions := model_locations_assumptions) :=
  Iff.rfl

/-- `obligation_Du2026Anderson_locations_1` at the variant's model `model_locations`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Du2026Anderson_locations_1_at_model : Prop :=
  obligation_Du2026Anderson_locations_1 (M := model_locations) (hassumptions := model_locations_assumptions)

theorem obligation_Du2026Anderson_locations_1_at_model_iff : obligation_Du2026Anderson_locations_1_at_model ↔
    obligation_Du2026Anderson_locations_1 (M := model_locations) (hassumptions := model_locations_assumptions) :=
  Iff.rfl

/-- `obligation_Cembrano2026Asymptotics_locations_2` at the variant's model `model_locations`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cembrano2026Asymptotics_locations_2_at_model : Prop :=
  obligation_Cembrano2026Asymptotics_locations_2 (M := model_locations) (hassumptions := model_locations_assumptions)

theorem obligation_Cembrano2026Asymptotics_locations_2_at_model_iff : obligation_Cembrano2026Asymptotics_locations_2_at_model ↔
    obligation_Cembrano2026Asymptotics_locations_2 (M := model_locations) (hassumptions := model_locations_assumptions) :=
  Iff.rfl

/-- `obligation_Cembrano2026Faster_locations_3` at the variant's model `model_locations`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cembrano2026Faster_locations_3_at_model : Prop :=
  obligation_Cembrano2026Faster_locations_3 (M := model_locations) (hassumptions := model_locations_assumptions)
    (anderson := MobilityMatters.Survey.SymmetricRendezvousSearch.Locations.andersonWeber MobilityMatters.Survey.SymmetricRendezvousSearch.Locations.awWait)

theorem obligation_Cembrano2026Faster_locations_3_at_model_iff : obligation_Cembrano2026Faster_locations_3_at_model ↔
    obligation_Cembrano2026Faster_locations_3 (M := model_locations) (hassumptions := model_locations_assumptions)
    (anderson := MobilityMatters.Survey.SymmetricRendezvousSearch.Locations.andersonWeber MobilityMatters.Survey.SymmetricRendezvousSearch.Locations.awWait) :=
  Iff.rfl

end Claims.symmetric_rendezvous_search
