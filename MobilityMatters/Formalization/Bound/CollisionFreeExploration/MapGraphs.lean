module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.MapGraphs
public import MobilityMatters.Assemble.CollisionFreeSpanningTree

@[expose] public section

/-!
# The rows of the variant `map_graphs` of the family `collision-free-exploration`, bound to its model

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

/-- `obligation_Czyzowicz2017Collisionfree_map_graphs_0` at the variant's model `model_map_graphs`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2017Collisionfree_map_graphs_0_at_model : Prop :=
  obligation_Czyzowicz2017Collisionfree_map_graphs_0 (M := model_map_graphs) (hassumptions := model_map_graphs_assumptions)
    (Q := MobilityMatters.Assemble.CollisionFree.cfSpanningTreeQuantities axes_map_graphs familyGoal)

theorem obligation_Czyzowicz2017Collisionfree_map_graphs_0_at_model_iff : obligation_Czyzowicz2017Collisionfree_map_graphs_0_at_model ↔
    obligation_Czyzowicz2017Collisionfree_map_graphs_0 (M := model_map_graphs) (hassumptions := model_map_graphs_assumptions)
    (Q := MobilityMatters.Assemble.CollisionFree.cfSpanningTreeQuantities axes_map_graphs familyGoal) :=
  Iff.rfl

/-- `obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0` at the variant's model `model_map_graphs`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model : Prop :=
  obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0 (M := model_map_graphs) (hassumptions := model_map_graphs_assumptions)
    (Q := MobilityMatters.Assemble.CollisionFree.cfSpanningTreeQuantities axes_map_graphs familyGoal)

theorem obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model_iff : obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0_at_model ↔
    obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0 (M := model_map_graphs) (hassumptions := model_map_graphs_assumptions)
    (Q := MobilityMatters.Assemble.CollisionFree.cfSpanningTreeQuantities axes_map_graphs familyGoal) :=
  Iff.rfl

/-- `obligation_optimal_colours_map_graphs` at the variant's model `model_map_graphs`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_map_graphs_at_model : Prop :=
  obligation_optimal_colours_map_graphs (M := model_map_graphs) (hassumptions := model_map_graphs_assumptions)

theorem obligation_optimal_colours_map_graphs_at_model_iff : obligation_optimal_colours_map_graphs_at_model ↔
    obligation_optimal_colours_map_graphs (M := model_map_graphs) (hassumptions := model_map_graphs_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_map_graphs` at the variant's model `model_map_graphs`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_map_graphs_at_model : Prop :=
  obligation_optimal_time_map_graphs (M := model_map_graphs) (hassumptions := model_map_graphs_assumptions)
    (Q := MobilityMatters.Assemble.CollisionFree.cfSpanningTreeQuantities axes_map_graphs familyGoal)

theorem obligation_optimal_time_map_graphs_at_model_iff : obligation_optimal_time_map_graphs_at_model ↔
    obligation_optimal_time_map_graphs (M := model_map_graphs) (hassumptions := model_map_graphs_assumptions)
    (Q := MobilityMatters.Assemble.CollisionFree.cfSpanningTreeQuantities axes_map_graphs familyGoal) :=
  Iff.rfl

end Claims.collision_free_exploration
