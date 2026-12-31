module

public import MobilityMatters.Survey.TreasureHunt.Models.Assumptions.Labelled
public import MobilityMatters.Survey.TreasureHunt.BallEdgesModel

@[expose] public section

/-!
# The rows of the variant `labelled` of the family `treasure-hunt`, bound to its model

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

/-- `obligation_Bouchard2023Almost_labelled_0` at the reviewed model `model_labelled_firstHit_ballEdgesLog`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bouchard2023Almost_labelled_0_at_model : Prop :=
  obligation_Bouchard2023Almost_labelled_0 (M := model_labelled_firstHit_ballEdgesLog) (hassumptions := model_labelled_firstHit_ballEdgesLog_assumptions)
    (instances := fun w => 2 ≤ MobilityMatters.Assemble.GraphAgents.srcRadius w)

theorem obligation_Bouchard2023Almost_labelled_0_at_model_iff : obligation_Bouchard2023Almost_labelled_0_at_model ↔
    obligation_Bouchard2023Almost_labelled_0 (M := model_labelled_firstHit_ballEdgesLog) (hassumptions := model_labelled_firstHit_ballEdgesLog_assumptions)
    (instances := fun w => 2 ≤ MobilityMatters.Assemble.GraphAgents.srcRadius w) :=
  Iff.rfl

/-- The class of instances of `obligation_Bouchard2023Almost_labelled_0_at_model` has a member that `model_labelled_firstHit_ballEdgesLog` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Bouchard2023Almost_labelled_0_at_model_inhabited : Prop :=
  ∃ alg : model_labelled_firstHit_ballEdgesLog.Algo, ∃ w : model_labelled_firstHit_ballEdgesLog.World, model_labelled_firstHit_ballEdgesLog.admits alg w ∧ (fun w => 2 ≤ MobilityMatters.Assemble.GraphAgents.srcRadius w) w

/-- `obligation_lb_Bouchard2023Almost_labelled_0` at the reviewed model `model_labelled_firstHit_ballEdges`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bouchard2023Almost_labelled_0_at_model : Prop :=
  obligation_lb_Bouchard2023Almost_labelled_0 (M := model_labelled_firstHit_ballEdges) (hassumptions := model_labelled_firstHit_ballEdges_assumptions)

theorem obligation_lb_Bouchard2023Almost_labelled_0_at_model_iff : obligation_lb_Bouchard2023Almost_labelled_0_at_model ↔
    obligation_lb_Bouchard2023Almost_labelled_0 (M := model_labelled_firstHit_ballEdges) (hassumptions := model_labelled_firstHit_ballEdges_assumptions) :=
  Iff.rfl

end Claims.treasure_hunt
