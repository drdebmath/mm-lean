module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoRadius2
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2ViewExpDef

@[expose] public section

/-!
# The rows of the variant `two_radius_2` of the family `collision-free-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.collision_free_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-- `obligation_Bhagat2025Deterministic_two_radius_2_0` at the variant's model `model_two_radius_2`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bhagat2025Deterministic_two_radius_2_0_at_model : Prop :=
  obligation_Bhagat2025Deterministic_two_radius_2_0 (M := model_two_radius_2) (hassumptions := model_two_radius_2_assumptions)
    (explores := fun R => ∃ P : MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2ViewExpDef.TwoRadius2ViewExp, P.ExploresWithin R)
    (knownBound := fun w => w.1.bound)

theorem obligation_Bhagat2025Deterministic_two_radius_2_0_at_model_iff : obligation_Bhagat2025Deterministic_two_radius_2_0_at_model ↔
    obligation_Bhagat2025Deterministic_two_radius_2_0 (M := model_two_radius_2) (hassumptions := model_two_radius_2_assumptions)
    (explores := fun R => ∃ P : MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2ViewExpDef.TwoRadius2ViewExp, P.ExploresWithin R)
    (knownBound := fun w => w.1.bound) :=
  Iff.rfl

/-- `obligation_Papin2026Deterministic_two_radius_2_1` at the variant's model `model_two_radius_2`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Papin2026Deterministic_two_radius_2_1_at_model : Prop :=
  obligation_Papin2026Deterministic_two_radius_2_1 (M := model_two_radius_2) (hassumptions := model_two_radius_2_assumptions)
    (explores := fun R => ∃ P : MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2ViewExpDef.TwoRadius2ViewExp, P.ExploresWithin R)
    (knownBound := fun w => w.1.bound)

theorem obligation_Papin2026Deterministic_two_radius_2_1_at_model_iff : obligation_Papin2026Deterministic_two_radius_2_1_at_model ↔
    obligation_Papin2026Deterministic_two_radius_2_1 (M := model_two_radius_2) (hassumptions := model_two_radius_2_assumptions)
    (explores := fun R => ∃ P : MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2ViewExpDef.TwoRadius2ViewExp, P.ExploresWithin R)
    (knownBound := fun w => w.1.bound) :=
  Iff.rfl

/-- `obligation_optimal_colours_two_radius_2` at the variant's model `model_two_radius_2`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_two_radius_2_at_model : Prop :=
  obligation_optimal_colours_two_radius_2 (M := model_two_radius_2) (hassumptions := model_two_radius_2_assumptions)

theorem obligation_optimal_colours_two_radius_2_at_model_iff : obligation_optimal_colours_two_radius_2_at_model ↔
    obligation_optimal_colours_two_radius_2 (M := model_two_radius_2) (hassumptions := model_two_radius_2_assumptions) :=
  Iff.rfl

end Claims.collision_free_exploration
