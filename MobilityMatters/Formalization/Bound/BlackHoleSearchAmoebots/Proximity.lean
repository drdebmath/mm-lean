module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.ParticleModel

@[expose] public section

/-!
# The rows of the variant `proximity` of the family `black-hole-search-amoebots`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.black_hole_search_amoebots

open MobilityMatters.Formalization
open MobilityMatters.Survey.BlackHoleSearchAmoebots

/-- `obligation_DiLuna2026Proximity_proximity_0` at the variant's model `model_proximity`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DiLuna2026Proximity_proximity_0_at_model : Prop :=
  obligation_DiLuna2026Proximity_proximity_0 (M := model_proximity) (hassumptions := model_proximity_assumptions)

theorem obligation_DiLuna2026Proximity_proximity_0_at_model_iff : obligation_DiLuna2026Proximity_proximity_0_at_model ↔
    obligation_DiLuna2026Proximity_proximity_0 (M := model_proximity) (hassumptions := model_proximity_assumptions) :=
  Iff.rfl

/-- `obligation_lb_DiLuna2026Proximity_proximity_1` at the variant's model `model_proximity`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_DiLuna2026Proximity_proximity_1_at_model : Prop :=
  obligation_lb_DiLuna2026Proximity_proximity_1 (M := model_proximity) (hassumptions := model_proximity_assumptions)

theorem obligation_lb_DiLuna2026Proximity_proximity_1_at_model_iff : obligation_lb_DiLuna2026Proximity_proximity_1_at_model ↔
    obligation_lb_DiLuna2026Proximity_proximity_1 (M := model_proximity) (hassumptions := model_proximity_assumptions) :=
  Iff.rfl

/-- `obligation_lb_DiLuna2026Proximity_proximity_2` at the variant's model `model_proximity`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_DiLuna2026Proximity_proximity_2_at_model : Prop :=
  obligation_lb_DiLuna2026Proximity_proximity_2 (M := model_proximity) (hassumptions := model_proximity_assumptions)

theorem obligation_lb_DiLuna2026Proximity_proximity_2_at_model_iff : obligation_lb_DiLuna2026Proximity_proximity_2_at_model ↔
    obligation_lb_DiLuna2026Proximity_proximity_2 (M := model_proximity) (hassumptions := model_proximity_assumptions) :=
  Iff.rfl

/-- `open_proximity_black_hole_search_amoebots_1` at the variant's model `model_proximity`: a proof counts for the row only with this statement (`accept.py`). -/
def open_proximity_black_hole_search_amoebots_1_at_model : Prop :=
  open_proximity_black_hole_search_amoebots_1 (M := model_proximity) (hassumptions := model_proximity_assumptions)

theorem open_proximity_black_hole_search_amoebots_1_at_model_iff : open_proximity_black_hole_search_amoebots_1_at_model ↔
    open_proximity_black_hole_search_amoebots_1 (M := model_proximity) (hassumptions := model_proximity_assumptions) :=
  Iff.rfl

end Claims.black_hole_search_amoebots
