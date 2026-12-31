module

public import MobilityMatters.Survey.Patrolling.Models.Assumptions.CircleTwoWay

@[expose] public section

/-!
# The rows of the variant `circle_two_way` of the family `patrolling`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.patrolling

open MobilityMatters.Formalization
open MobilityMatters.Survey.Patrolling.Models

/-- `obligation_Czyzowicz2011Patrolling_circle_two_way_0` at the variant's model `model_circle_two_way`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2011Patrolling_circle_two_way_0_at_model : Prop :=
  obligation_Czyzowicz2011Patrolling_circle_two_way_0 (M := model_circle_two_way) (hassumptions := model_circle_two_way_assumptions)

theorem obligation_Czyzowicz2011Patrolling_circle_two_way_0_at_model_iff : obligation_Czyzowicz2011Patrolling_circle_two_way_0_at_model ↔
    obligation_Czyzowicz2011Patrolling_circle_two_way_0 (M := model_circle_two_way) (hassumptions := model_circle_two_way_assumptions) :=
  Iff.rfl

/-- `obligation_Dumitrescu2014Fence_circle_two_way_1` at the variant's model `model_circle_two_way`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dumitrescu2014Fence_circle_two_way_1_at_model : Prop :=
  obligation_Dumitrescu2014Fence_circle_two_way_1 (M := model_circle_two_way) (hassumptions := model_circle_two_way_assumptions)

theorem obligation_Dumitrescu2014Fence_circle_two_way_1_at_model_iff : obligation_Dumitrescu2014Fence_circle_two_way_1_at_model ↔
    obligation_Dumitrescu2014Fence_circle_two_way_1 (M := model_circle_two_way) (hassumptions := model_circle_two_way_assumptions) :=
  Iff.rfl

end Claims.patrolling
