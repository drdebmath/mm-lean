module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresencePebbles

@[expose] public section

/-!
# The rows of the variant `two_presence_pebbles` of the family `collision-free-exploration`, bound to its model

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

/-- `obligation_Das2025Collisionfree_two_presence_pebbles_0` at the variant's model `model_two_presence_pebbles`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Das2025Collisionfree_two_presence_pebbles_0_at_model : Prop :=
  obligation_Das2025Collisionfree_two_presence_pebbles_0 (M := model_two_presence_pebbles) (hassumptions := model_two_presence_pebbles_assumptions)

theorem obligation_Das2025Collisionfree_two_presence_pebbles_0_at_model_iff : obligation_Das2025Collisionfree_two_presence_pebbles_0_at_model ↔
    obligation_Das2025Collisionfree_two_presence_pebbles_0 (M := model_two_presence_pebbles) (hassumptions := model_two_presence_pebbles_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Das2025Collisionfree_two_presence_pebbles_0` at the variant's model `model_two_presence_pebbles`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Das2025Collisionfree_two_presence_pebbles_0_at_model : Prop :=
  obligation_lb_Das2025Collisionfree_two_presence_pebbles_0 (M := model_two_presence_pebbles) (hassumptions := model_two_presence_pebbles_assumptions)

theorem obligation_lb_Das2025Collisionfree_two_presence_pebbles_0_at_model_iff : obligation_lb_Das2025Collisionfree_two_presence_pebbles_0_at_model ↔
    obligation_lb_Das2025Collisionfree_two_presence_pebbles_0 (M := model_two_presence_pebbles) (hassumptions := model_two_presence_pebbles_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_two_presence_pebbles` at the variant's model `model_two_presence_pebbles`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_two_presence_pebbles_at_model : Prop :=
  obligation_optimal_colours_two_presence_pebbles (M := model_two_presence_pebbles) (hassumptions := model_two_presence_pebbles_assumptions)

theorem obligation_optimal_colours_two_presence_pebbles_at_model_iff : obligation_optimal_colours_two_presence_pebbles_at_model ↔
    obligation_optimal_colours_two_presence_pebbles (M := model_two_presence_pebbles) (hassumptions := model_two_presence_pebbles_assumptions) :=
  Iff.rfl

/-- `open_two_presence_pebbles_collision_free_exploration_0` at the variant's model `model_two_presence_pebbles`: a proof counts for the row only with this statement (`accept.py`). -/
def open_two_presence_pebbles_collision_free_exploration_0_at_model : Prop :=
  open_two_presence_pebbles_collision_free_exploration_0 (M := model_two_presence_pebbles) (hassumptions := model_two_presence_pebbles_assumptions)

theorem open_two_presence_pebbles_collision_free_exploration_0_at_model_iff : open_two_presence_pebbles_collision_free_exploration_0_at_model ↔
    open_two_presence_pebbles_collision_free_exploration_0 (M := model_two_presence_pebbles) (hassumptions := model_two_presence_pebbles_assumptions) :=
  Iff.rfl

end Claims.collision_free_exploration
