module

public import MobilityMatters.Survey.CentralisedTransformations.Models.Assumptions.Sliding

@[expose] public section

/-!
# The rows of the variant `sliding` of the family `centralised-transformations`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.centralised_transformations

open MobilityMatters.Formalization
open MobilityMatters.Survey.CentralisedTransformations.Models

/-- `obligation_Michail2019Transformation_sliding_0` at the variant's model `model_sliding_parallel`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Michail2019Transformation_sliding_0_at_model : Prop :=
  obligation_Michail2019Transformation_sliding_0 (M := model_sliding_parallel) (hassumptions := model_sliding_parallel_assumptions)

theorem obligation_Michail2019Transformation_sliding_0_at_model_iff : obligation_Michail2019Transformation_sliding_0_at_model ↔
    obligation_Michail2019Transformation_sliding_0 (M := model_sliding_parallel) (hassumptions := model_sliding_parallel_assumptions) :=
  Iff.rfl

/-- `obligation_Michail2019Transformation_sliding_0_moves` at the variant's model `model_sliding`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Michail2019Transformation_sliding_0_moves_at_model : Prop :=
  obligation_Michail2019Transformation_sliding_0_moves (M := model_sliding) (hassumptions := model_sliding_assumptions)

theorem obligation_Michail2019Transformation_sliding_0_moves_at_model_iff : obligation_Michail2019Transformation_sliding_0_moves_at_model ↔
    obligation_Michail2019Transformation_sliding_0_moves (M := model_sliding) (hassumptions := model_sliding_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Michail2019Transformation_sliding_0` at the variant's model `model_sliding`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Michail2019Transformation_sliding_0_at_model : Prop :=
  obligation_lb_Michail2019Transformation_sliding_0 (M := model_sliding) (hassumptions := model_sliding_assumptions)

theorem obligation_lb_Michail2019Transformation_sliding_0_at_model_iff : obligation_lb_Michail2019Transformation_sliding_0_at_model ↔
    obligation_lb_Michail2019Transformation_sliding_0 (M := model_sliding) (hassumptions := model_sliding_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Michail2019Transformation_sliding_1` at the variant's model `model_sliding_parallel`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Michail2019Transformation_sliding_1_at_model : Prop :=
  obligation_lb_Michail2019Transformation_sliding_1 (M := model_sliding_parallel) (hassumptions := model_sliding_parallel_assumptions)

theorem obligation_lb_Michail2019Transformation_sliding_1_at_model_iff : obligation_lb_Michail2019Transformation_sliding_1_at_model ↔
    obligation_lb_Michail2019Transformation_sliding_1 (M := model_sliding_parallel) (hassumptions := model_sliding_parallel_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_moves_sliding` at the variant's model `model_sliding`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_moves_sliding_at_model : Prop :=
  obligation_optimal_moves_sliding (M := model_sliding) (hassumptions := model_sliding_assumptions)

theorem obligation_optimal_moves_sliding_at_model_iff : obligation_optimal_moves_sliding_at_model ↔
    obligation_optimal_moves_sliding (M := model_sliding) (hassumptions := model_sliding_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_sliding` at the variant's model `model_sliding_parallel`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_sliding_at_model : Prop :=
  obligation_optimal_time_sliding (M := model_sliding_parallel) (hassumptions := model_sliding_parallel_assumptions)

theorem obligation_optimal_time_sliding_at_model_iff : obligation_optimal_time_sliding_at_model ↔
    obligation_optimal_time_sliding (M := model_sliding_parallel) (hassumptions := model_sliding_parallel_assumptions) :=
  Iff.rfl

end Claims.centralised_transformations
