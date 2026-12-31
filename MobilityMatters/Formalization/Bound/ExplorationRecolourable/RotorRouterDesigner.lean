module

public import MobilityMatters.Survey.ExplorationRecolourable.RotorRouterDesigner

@[expose] public section

/-!
# The rows of the variant `rotor_router_designer` of the family `exploration-recolourable`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.exploration_recolourable

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationRecolourable

/-- `obligation_Bampas2009LockIn_rotor_router_designer_0` at the variant's model `model_rotor_router_designer`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bampas2009LockIn_rotor_router_designer_0_at_model : Prop :=
  obligation_Bampas2009LockIn_rotor_router_designer_0 (M := model_rotor_router_designer) (hassumptions := model_rotor_router_designer_assumptions)

theorem obligation_Bampas2009LockIn_rotor_router_designer_0_at_model_iff : obligation_Bampas2009LockIn_rotor_router_designer_0_at_model ↔
    obligation_Bampas2009LockIn_rotor_router_designer_0 (M := model_rotor_router_designer) (hassumptions := model_rotor_router_designer_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_memory_rotor_router_designer` at the variant's model `model_rotor_router_designer`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_memory_rotor_router_designer_at_model : Prop :=
  obligation_optimal_memory_rotor_router_designer (M := model_rotor_router_designer) (hassumptions := model_rotor_router_designer_assumptions)

theorem obligation_optimal_memory_rotor_router_designer_at_model_iff : obligation_optimal_memory_rotor_router_designer_at_model ↔
    obligation_optimal_memory_rotor_router_designer (M := model_rotor_router_designer) (hassumptions := model_rotor_router_designer_assumptions) :=
  Iff.rfl

end Claims.exploration_recolourable
