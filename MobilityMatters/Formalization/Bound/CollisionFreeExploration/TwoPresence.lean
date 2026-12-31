module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresence

@[expose] public section

/-!
# The rows of the variant `two_presence` of the family `collision-free-exploration`, bound to its model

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

/-- `obligation_lb_Das2025Collisionfree_two_presence_0` at the variant's model `model_two_presence`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Das2025Collisionfree_two_presence_0_at_model : Prop :=
  obligation_lb_Das2025Collisionfree_two_presence_0 (M := model_two_presence) (hassumptions := model_two_presence_assumptions)
    (instances := fun w => ∀ i, w.1.wake i = 0)

theorem obligation_lb_Das2025Collisionfree_two_presence_0_at_model_iff : obligation_lb_Das2025Collisionfree_two_presence_0_at_model ↔
    obligation_lb_Das2025Collisionfree_two_presence_0 (M := model_two_presence) (hassumptions := model_two_presence_assumptions)
    (instances := fun w => ∀ i, w.1.wake i = 0) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Das2025Collisionfree_two_presence_0_at_model` has a member that `model_two_presence` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Das2025Collisionfree_two_presence_0_at_model_inhabited : Prop :=
  ∃ alg : model_two_presence.Algo, ∃ w : model_two_presence.World, model_two_presence.admits alg w ∧ (fun w => ∀ i, w.1.wake i = 0) w

/-- `obligation_optimal_colours_two_presence` at the variant's model `model_two_presence`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_two_presence_at_model : Prop :=
  obligation_optimal_colours_two_presence (M := model_two_presence) (hassumptions := model_two_presence_assumptions)

theorem obligation_optimal_colours_two_presence_at_model_iff : obligation_optimal_colours_two_presence_at_model ↔
    obligation_optimal_colours_two_presence (M := model_two_presence) (hassumptions := model_two_presence_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_two_presence` at the variant's model `model_two_presence`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_two_presence_at_model : Prop :=
  obligation_optimal_time_two_presence (M := model_two_presence) (hassumptions := model_two_presence_assumptions)
    (instances := fun w => ∀ i, w.1.wake i = 0)

theorem obligation_optimal_time_two_presence_at_model_iff : obligation_optimal_time_two_presence_at_model ↔
    obligation_optimal_time_two_presence (M := model_two_presence) (hassumptions := model_two_presence_assumptions)
    (instances := fun w => ∀ i, w.1.wake i = 0) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_time_two_presence_at_model` has a member that `model_two_presence` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_time_two_presence_at_model_inhabited : Prop :=
  ∃ alg : model_two_presence.Algo, ∃ w : model_two_presence.World, model_two_presence.admits alg w ∧ (fun w => ∀ i, w.1.wake i = 0) w

end Claims.collision_free_exploration
