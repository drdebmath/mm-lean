module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.ParticleModel

@[expose] public section

/-!
# The rows of the variant `exact` of the family `black-hole-search-amoebots`, bound to its model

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

/-- `obligation_lb_DiLuna2026Proximity_exact_1` at the variant's model `model_exact`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_DiLuna2026Proximity_exact_1_at_model : Prop :=
  obligation_lb_DiLuna2026Proximity_exact_1 (M := model_exact) (hassumptions := model_exact_assumptions)

theorem obligation_lb_DiLuna2026Proximity_exact_1_at_model_iff : obligation_lb_DiLuna2026Proximity_exact_1_at_model ↔
    obligation_lb_DiLuna2026Proximity_exact_1 (M := model_exact) (hassumptions := model_exact_assumptions) :=
  Iff.rfl

end Claims.black_hole_search_amoebots
