module

public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.RegularBall
public import MobilityMatters.Survey.Rendezvous.InternalRegular
public import MobilityMatters.Survey.Rendezvous.CoverageModels

@[expose] public section

/-!
# The rows of the variant `labelled_infinite_trees` of the family `rendezvous`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.rendezvous

open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models

/-- `obligation_Bhagat2024Deterministic_labelled_infinite_trees_0` at the reviewed model `model_labelled_infinite_trees_regBall`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model : Prop :=
  obligation_Bhagat2024Deterministic_labelled_infinite_trees_0 (M := model_labelled_infinite_trees_regBall) (hassumptions := model_labelled_infinite_trees_assumptions)
    (instances := fun w => MobilityMatters.Survey.Rendezvous.InternalRegular w)

theorem obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_iff : obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model ↔
    obligation_Bhagat2024Deterministic_labelled_infinite_trees_0 (M := model_labelled_infinite_trees_regBall) (hassumptions := model_labelled_infinite_trees_assumptions)
    (instances := fun w => MobilityMatters.Survey.Rendezvous.InternalRegular w) :=
  Iff.rfl

/-- The class of instances of `obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model` has a member that `model_labelled_infinite_trees_regBall` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited : Prop :=
  ∃ alg : model_labelled_infinite_trees_regBall.Algo, ∃ w : model_labelled_infinite_trees_regBall.World, model_labelled_infinite_trees_regBall.admits alg w ∧ (fun w => MobilityMatters.Survey.Rendezvous.InternalRegular w) w

/-- `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0` at the reviewed model `model_labelled_infinite_trees_startBall`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model : Prop :=
  obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0 (M := model_labelled_infinite_trees_startBall) (hassumptions := model_labelled_infinite_trees_assumptions)
    (instances := fun w => MobilityMatters.Survey.Rendezvous.InternalRegular w)

theorem obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_iff : obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model ↔
    obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0 (M := model_labelled_infinite_trees_startBall) (hassumptions := model_labelled_infinite_trees_assumptions)
    (instances := fun w => MobilityMatters.Survey.Rendezvous.InternalRegular w) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model` has a member that `model_labelled_infinite_trees_startBall` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited : Prop :=
  ∃ alg : model_labelled_infinite_trees_startBall.Algo, ∃ w : model_labelled_infinite_trees_startBall.World, model_labelled_infinite_trees_startBall.admits alg w ∧ (fun w => MobilityMatters.Survey.Rendezvous.InternalRegular w) w

end Claims.rendezvous
