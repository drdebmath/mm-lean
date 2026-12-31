module

public import MobilityMatters.Survey.DynamicExploration.Models.Assumptions.Ring

@[expose] public section

/-!
# The rows of the variant `ring` of the family `dynamic-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.dynamic_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.DynamicExploration.Models

/-- `obligation_DiLuna2020Dynamic_ring_0` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DiLuna2020Dynamic_ring_0_at_model : Prop :=
  obligation_DiLuna2020Dynamic_ring_0 (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_DiLuna2020Dynamic_ring_0_at_model_iff : obligation_DiLuna2020Dynamic_ring_0_at_model ↔
    obligation_DiLuna2020Dynamic_ring_0 (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_Mandal2023Live_ring_1` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Mandal2023Live_ring_1_at_model : Prop :=
  obligation_Mandal2023Live_ring_1 (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_Mandal2023Live_ring_1_at_model_iff : obligation_Mandal2023Live_ring_1_at_model ↔
    obligation_Mandal2023Live_ring_1 (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_Das2022Landmark_ring_2` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Das2022Landmark_ring_2_at_model : Prop :=
  obligation_Das2022Landmark_ring_2 (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_Das2022Landmark_ring_2_at_model_iff : obligation_Das2022Landmark_ring_2_at_model ↔
    obligation_Das2022Landmark_ring_2 (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_lb_DiLuna2020Dynamic_ring_0` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_DiLuna2020Dynamic_ring_0_at_model : Prop :=
  obligation_lb_DiLuna2020Dynamic_ring_0 (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_lb_DiLuna2020Dynamic_ring_0_at_model_iff : obligation_lb_DiLuna2020Dynamic_ring_0_at_model ↔
    obligation_lb_DiLuna2020Dynamic_ring_0 (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_ring` at the variant's model `model_ring`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_ring_at_model : Prop :=
  obligation_optimal_agents_ring (M := model_ring) (hassumptions := model_ring_assumptions)

theorem obligation_optimal_agents_ring_at_model_iff : obligation_optimal_agents_ring_at_model ↔
    obligation_optimal_agents_ring (M := model_ring) (hassumptions := model_ring_assumptions) :=
  Iff.rfl

end Claims.dynamic_exploration
