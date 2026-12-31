module

public import MobilityMatters.Survey.TreasureHunt.PebbleModel

@[expose] public section

/-!
# The rows of the variant `pebbles` of the family `treasure-hunt`, bound to its model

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
open MobilityMatters.Survey.TreasureHunt.Models

/-- `obligation_Gorain2022Pebble_pebbles_0` at the reviewed model `model_pebbles_hunt`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Gorain2022Pebble_pebbles_0_at_model : Prop :=
  obligation_Gorain2022Pebble_pebbles_0 (M := model_pebbles_hunt) (hassumptions := model_pebbles_hunt_assumptions)
    (dist := MobilityMatters.Survey.TreasureHunt.Models.pebbleD)

theorem obligation_Gorain2022Pebble_pebbles_0_at_model_iff : obligation_Gorain2022Pebble_pebbles_0_at_model ↔
    obligation_Gorain2022Pebble_pebbles_0 (M := model_pebbles_hunt) (hassumptions := model_pebbles_hunt_assumptions)
    (dist := MobilityMatters.Survey.TreasureHunt.Models.pebbleD) :=
  Iff.rfl

end Claims.treasure_hunt
