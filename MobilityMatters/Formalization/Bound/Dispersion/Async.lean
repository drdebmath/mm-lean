module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Async

@[expose] public section

/-!
# The rows of the variant `async` of the family `dispersion`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.dispersion

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models

/-- `obligation_Kshemkalyani2019Efficient_async_0` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kshemkalyani2019Efficient_async_0_at_model : Prop :=
  obligation_Kshemkalyani2019Efficient_async_0 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Kshemkalyani2019Efficient_async_0_at_model_iff : obligation_Kshemkalyani2019Efficient_async_0_at_model ↔
    obligation_Kshemkalyani2019Efficient_async_0 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_Kshemkalyani2021NearOptimal_async_1` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kshemkalyani2021NearOptimal_async_1_at_model : Prop :=
  obligation_Kshemkalyani2021NearOptimal_async_1 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Kshemkalyani2021NearOptimal_async_1_at_model_iff : obligation_Kshemkalyani2021NearOptimal_async_1_at_model ↔
    obligation_Kshemkalyani2021NearOptimal_async_1 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_Kshemkalyani2025Almost_async_2` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kshemkalyani2025Almost_async_2_at_model : Prop :=
  obligation_Kshemkalyani2025Almost_async_2 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Kshemkalyani2025Almost_async_2_at_model_iff : obligation_Kshemkalyani2025Almost_async_2_at_model ↔
    obligation_Kshemkalyani2025Almost_async_2 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_Pattanayak2025OptimalAsync_async_3` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pattanayak2025OptimalAsync_async_3_at_model : Prop :=
  obligation_Pattanayak2025OptimalAsync_async_3 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Pattanayak2025OptimalAsync_async_3_at_model_iff : obligation_Pattanayak2025OptimalAsync_async_3_at_model ↔
    obligation_Pattanayak2025OptimalAsync_async_3 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_Pattanayak2025OptimalAsync_async_3_rooted` at the variant's model `model_async`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model : Prop :=
  obligation_Pattanayak2025OptimalAsync_async_3_rooted (M := model_async) (hassumptions := model_async_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start)

theorem obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model_iff : obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model ↔
    obligation_Pattanayak2025OptimalAsync_async_3_rooted (M := model_async) (hassumptions := model_async_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start) :=
  Iff.rfl

/-- The class of instances of `obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model` has a member that `model_async` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model_inhabited : Prop :=
  ∃ alg : model_async.Algo, ∃ w : model_async.World, model_async.admits alg w ∧ (fun w => MobilityMatters.Graphs.Rooted w.start) w

/-- `obligation_lb_Kshemkalyani2019Efficient_async_0` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kshemkalyani2019Efficient_async_0_at_model : Prop :=
  obligation_lb_Kshemkalyani2019Efficient_async_0 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_lb_Kshemkalyani2019Efficient_async_0_at_model_iff : obligation_lb_Kshemkalyani2019Efficient_async_0_at_model ↔
    obligation_lb_Kshemkalyani2019Efficient_async_0 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Augustine2018Tradeoffs_async_1` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Augustine2018Tradeoffs_async_1_at_model : Prop :=
  obligation_lb_Augustine2018Tradeoffs_async_1 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_lb_Augustine2018Tradeoffs_async_1_at_model_iff : obligation_lb_Augustine2018Tradeoffs_async_1_at_model ↔
    obligation_lb_Augustine2018Tradeoffs_async_1 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_async` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_async_at_model : Prop :=
  obligation_optimal_time_async (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_optimal_time_async_at_model_iff : obligation_optimal_time_async_at_model ↔
    obligation_optimal_time_async (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

end Claims.dispersion
