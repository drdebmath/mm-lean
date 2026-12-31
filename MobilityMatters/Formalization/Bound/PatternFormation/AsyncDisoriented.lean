module

public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.AsyncDisoriented
public import MobilityMatters.Survey.PatternFormation.Goal

@[expose] public section

/-!
# The rows of the variant `async_disoriented` of the family `pattern-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.pattern_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.PatternFormation.Models

/-- `obligation_Cicerone2019Asynchronous_async_disoriented_1` at the variant's model `model_async_disoriented`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model : Prop :=
  obligation_Cicerone2019Asynchronous_async_disoriented_1 (M := model_async_disoriented) (hassumptions := model_async_disoriented_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.IsLeaderConfig w.1.2.start)

theorem obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model_iff : obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model ↔
    obligation_Cicerone2019Asynchronous_async_disoriented_1 (M := model_async_disoriented) (hassumptions := model_async_disoriented_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.IsLeaderConfig w.1.2.start) :=
  Iff.rfl

/-- The class of instances of `obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model` has a member that `model_async_disoriented` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Cicerone2019Asynchronous_async_disoriented_1_at_model_inhabited : Prop :=
  ∃ alg : model_async_disoriented.Algo, ∃ w : model_async_disoriented.World, model_async_disoriented.admits alg w ∧ (fun w => MobilityMatters.Survey.PatternFormation.IsLeaderConfig w.1.2.start) w

/-- `obligation_lb_Flocchini2008Arbitrary_async_disoriented_0` at the variant's model `model_async_disoriented`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Flocchini2008Arbitrary_async_disoriented_0_at_model : Prop :=
  obligation_lb_Flocchini2008Arbitrary_async_disoriented_0 (M := model_async_disoriented) (hassumptions := model_async_disoriented_assumptions)

theorem obligation_lb_Flocchini2008Arbitrary_async_disoriented_0_at_model_iff : obligation_lb_Flocchini2008Arbitrary_async_disoriented_0_at_model ↔
    obligation_lb_Flocchini2008Arbitrary_async_disoriented_0 (M := model_async_disoriented) (hassumptions := model_async_disoriented_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_async_disoriented` at the variant's model `model_async_disoriented`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_async_disoriented_at_model : Prop :=
  obligation_optimal_colours_async_disoriented (M := model_async_disoriented) (hassumptions := model_async_disoriented_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.IsLeaderConfig w.1.2.start)

theorem obligation_optimal_colours_async_disoriented_at_model_iff : obligation_optimal_colours_async_disoriented_at_model ↔
    obligation_optimal_colours_async_disoriented (M := model_async_disoriented) (hassumptions := model_async_disoriented_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.IsLeaderConfig w.1.2.start) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_colours_async_disoriented_at_model` has a member that `model_async_disoriented` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_colours_async_disoriented_at_model_inhabited : Prop :=
  ∃ alg : model_async_disoriented.Algo, ∃ w : model_async_disoriented.World, model_async_disoriented.admits alg w ∧ (fun w => MobilityMatters.Survey.PatternFormation.IsLeaderConfig w.1.2.start) w

end Claims.pattern_formation
