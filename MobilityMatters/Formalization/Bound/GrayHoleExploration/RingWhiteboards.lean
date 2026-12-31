module

public import MobilityMatters.Survey.GrayHoleExploration.Models

@[expose] public section

/-!
# The rows of the variant `ring_whiteboards` of the family `gray-hole-exploration`, bound to its model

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

/-- `obligation_Goswami2025Perpetual_ring_whiteboards_0` at the variant's model `model_ring_whiteboards`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Goswami2025Perpetual_ring_whiteboards_0_at_model : Prop :=
  obligation_Goswami2025Perpetual_ring_whiteboards_0 (M := model_ring_whiteboards) (hassumptions := model_ring_whiteboards_assumptions)

theorem obligation_Goswami2025Perpetual_ring_whiteboards_0_at_model_iff : obligation_Goswami2025Perpetual_ring_whiteboards_0_at_model ↔
    obligation_Goswami2025Perpetual_ring_whiteboards_0 (M := model_ring_whiteboards) (hassumptions := model_ring_whiteboards_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Goswami2025Perpetual_ring_whiteboards_0` at the variant's model `model_ring_whiteboards`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Goswami2025Perpetual_ring_whiteboards_0_at_model : Prop :=
  obligation_lb_Goswami2025Perpetual_ring_whiteboards_0 (M := model_ring_whiteboards) (hassumptions := model_ring_whiteboards_assumptions)

theorem obligation_lb_Goswami2025Perpetual_ring_whiteboards_0_at_model_iff : obligation_lb_Goswami2025Perpetual_ring_whiteboards_0_at_model ↔
    obligation_lb_Goswami2025Perpetual_ring_whiteboards_0 (M := model_ring_whiteboards) (hassumptions := model_ring_whiteboards_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_ring_whiteboards` at the variant's model `model_ring_whiteboards`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_ring_whiteboards_at_model : Prop :=
  obligation_optimal_agents_ring_whiteboards (M := model_ring_whiteboards) (hassumptions := model_ring_whiteboards_assumptions)

theorem obligation_optimal_agents_ring_whiteboards_at_model_iff : obligation_optimal_agents_ring_whiteboards_at_model ↔
    obligation_optimal_agents_ring_whiteboards (M := model_ring_whiteboards) (hassumptions := model_ring_whiteboards_assumptions) :=
  Iff.rfl

end Claims.gray_hole_exploration
