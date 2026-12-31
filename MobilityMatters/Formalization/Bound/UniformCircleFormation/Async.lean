module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.Async
public import MobilityMatters.Survey.UniformCircleFormation.ColocatedRow

@[expose] public section

/-!
# The rows of the variant `async` of the family `uniform-circle-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.uniform_circle_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- `obligation_Flocchini2017Uniform_async_0` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Flocchini2017Uniform_async_0_at_model : Prop :=
  obligation_Flocchini2017Uniform_async_0 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Flocchini2017Uniform_async_0_at_model_iff : obligation_Flocchini2017Uniform_async_0_at_model ↔
    obligation_Flocchini2017Uniform_async_0 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_Mamino2016Square_async_1` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Mamino2016Square_async_1_at_model : Prop :=
  obligation_Mamino2016Square_async_1 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Mamino2016Square_async_1_at_model_iff : obligation_Mamino2016Square_async_1_at_model ↔
    obligation_Mamino2016Square_async_1 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Flocchini2017Uniform_async_0` at the reviewed model `model_async_anyStart`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Flocchini2017Uniform_async_0_at_model : Prop :=
  obligation_lb_Flocchini2017Uniform_async_0 (M := model_async_anyStart) (hassumptions := MobilityMatters.Survey.UniformCircleFormation.ColocatedRow.model_async_anyStart_assumptions)
    (instances := colocatedStart)

theorem obligation_lb_Flocchini2017Uniform_async_0_at_model_iff : obligation_lb_Flocchini2017Uniform_async_0_at_model ↔
    obligation_lb_Flocchini2017Uniform_async_0 (M := model_async_anyStart) (hassumptions := MobilityMatters.Survey.UniformCircleFormation.ColocatedRow.model_async_anyStart_assumptions)
    (instances := colocatedStart) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Flocchini2017Uniform_async_0_at_model` has a member that `model_async_anyStart` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Flocchini2017Uniform_async_0_at_model_inhabited : Prop :=
  ∃ alg : model_async_anyStart.Algo, ∃ w : model_async_anyStart.World, model_async_anyStart.admits alg w ∧ (colocatedStart) w

/-- `obligation_optimal_colours_async` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_async_at_model : Prop :=
  obligation_optimal_colours_async (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_optimal_colours_async_at_model_iff : obligation_optimal_colours_async_at_model ↔
    obligation_optimal_colours_async (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

end Claims.uniform_circle_formation
