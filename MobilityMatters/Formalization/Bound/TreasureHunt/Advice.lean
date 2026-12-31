module

public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Advice
public import MobilityMatters.Survey.TreasureHunt.AdviceModel

@[expose] public section

/-!
# The rows of the variant `advice` of the family `treasure-hunt`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.treasure_hunt

open MobilityMatters.Formalization
open MobilityMatters.Survey.TreasureHunt.Models

/-- `obligation_Miller2015Tradeoffs_advice_0` at the reviewed model `model_advice_graph`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Miller2015Tradeoffs_advice_0_at_model : Prop :=
  obligation_Miller2015Tradeoffs_advice_0 (M := model_advice_graph) (hassumptions := model_advice_graph_assumptions)
    (instances := fun w => MobilityMatters.Survey.TreasureHunt.Models.MillerRange w)

theorem obligation_Miller2015Tradeoffs_advice_0_at_model_iff : obligation_Miller2015Tradeoffs_advice_0_at_model ↔
    obligation_Miller2015Tradeoffs_advice_0 (M := model_advice_graph) (hassumptions := model_advice_graph_assumptions)
    (instances := fun w => MobilityMatters.Survey.TreasureHunt.Models.MillerRange w) :=
  Iff.rfl

/-- The class of instances of `obligation_Miller2015Tradeoffs_advice_0_at_model` has a member that `model_advice_graph` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Miller2015Tradeoffs_advice_0_at_model_inhabited : Prop :=
  ∃ alg : model_advice_graph.Algo, ∃ w : model_advice_graph.World, model_advice_graph.admits alg w ∧ (fun w => MobilityMatters.Survey.TreasureHunt.Models.MillerRange w) w

end Claims.treasure_hunt
