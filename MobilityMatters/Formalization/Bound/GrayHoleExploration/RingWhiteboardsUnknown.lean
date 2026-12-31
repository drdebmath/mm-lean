module

public import MobilityMatters.Survey.GrayHoleExploration.Models

@[expose] public section

/-!
# The rows of the variant `ring_whiteboards_unknown` of the family `gray-hole-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gray_hole_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.GrayHoleExploration.Models

/-- `obligation_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0` at the variant's model `model_ring_whiteboards_unknown`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0_at_model : Prop :=
  obligation_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0 (M := model_ring_whiteboards_unknown) (hassumptions := model_ring_whiteboards_unknown_assumptions)

theorem obligation_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0_at_model_iff : obligation_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0_at_model ↔
    obligation_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0 (M := model_ring_whiteboards_unknown) (hassumptions := model_ring_whiteboards_unknown_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0` at the variant's model `model_ring_whiteboards_unknown`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0_at_model : Prop :=
  obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0 (M := model_ring_whiteboards_unknown) (hassumptions := model_ring_whiteboards_unknown_assumptions)

theorem obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0_at_model_iff : obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0_at_model ↔
    obligation_lb_Bhattacharya2026GrayHole_ring_whiteboards_unknown_0 (M := model_ring_whiteboards_unknown) (hassumptions := model_ring_whiteboards_unknown_assumptions) :=
  Iff.rfl

/-- `open_ring_whiteboards_unknown_gray_hole_exploration_0` at the variant's model `model_ring_whiteboards_unknown`: a proof counts for the row only with this statement (`accept.py`). -/
def open_ring_whiteboards_unknown_gray_hole_exploration_0_at_model : Prop :=
  open_ring_whiteboards_unknown_gray_hole_exploration_0 (M := model_ring_whiteboards_unknown) (hassumptions := model_ring_whiteboards_unknown_assumptions)

theorem open_ring_whiteboards_unknown_gray_hole_exploration_0_at_model_iff : open_ring_whiteboards_unknown_gray_hole_exploration_0_at_model ↔
    open_ring_whiteboards_unknown_gray_hole_exploration_0 (M := model_ring_whiteboards_unknown) (hassumptions := model_ring_whiteboards_unknown_assumptions) :=
  Iff.rfl

end Claims.gray_hole_exploration
