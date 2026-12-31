module

public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.Grid

@[expose] public section

/-!
# The rows of the variant `grid` of the family `oblivious-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.oblivious_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.ObliviousExploration.Models

/-- `obligation_Devismes2012Grid_grid_0` at the variant's model `model_grid`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Devismes2012Grid_grid_0_at_model : Prop :=
  obligation_Devismes2012Grid_grid_0 (M := model_grid) (hassumptions := model_grid_assumptions)
    (instances := threeRobotGrid_grid)

theorem obligation_Devismes2012Grid_grid_0_at_model_iff : obligation_Devismes2012Grid_grid_0_at_model ↔
    obligation_Devismes2012Grid_grid_0 (M := model_grid) (hassumptions := model_grid_assumptions)
    (instances := threeRobotGrid_grid) :=
  Iff.rfl

/-- The class of instances of `obligation_Devismes2012Grid_grid_0_at_model` has a member that `model_grid` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Devismes2012Grid_grid_0_at_model_inhabited : Prop :=
  ∃ alg : model_grid.Algo, ∃ w : model_grid.World, model_grid.admits alg w ∧ (threeRobotGrid_grid) w

/-- `obligation_lb_Devismes2012Grid_grid_0` at the variant's model `model_grid`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Devismes2012Grid_grid_0_at_model : Prop :=
  obligation_lb_Devismes2012Grid_grid_0 (M := model_grid) (hassumptions := model_grid_assumptions)

theorem obligation_lb_Devismes2012Grid_grid_0_at_model_iff : obligation_lb_Devismes2012Grid_grid_0_at_model ↔
    obligation_lb_Devismes2012Grid_grid_0 (M := model_grid) (hassumptions := model_grid_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_grid` at the variant's model `model_grid`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_grid_at_model : Prop :=
  obligation_optimal_agents_grid (M := model_grid) (hassumptions := model_grid_assumptions)
    (instances := threeRobotGrid_grid)

theorem obligation_optimal_agents_grid_at_model_iff : obligation_optimal_agents_grid_at_model ↔
    obligation_optimal_agents_grid (M := model_grid) (hassumptions := model_grid_assumptions)
    (instances := threeRobotGrid_grid) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_agents_grid_at_model` has a member that `model_grid` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_agents_grid_at_model_inhabited : Prop :=
  ∃ alg : model_grid.Algo, ∃ w : model_grid.World, model_grid.admits alg w ∧ (threeRobotGrid_grid) w

end Claims.oblivious_exploration
