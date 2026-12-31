module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DirectedHop
public import MobilityMatters.Survey.Dispersion.DirectedOutside

@[expose] public section

/-!
# The rows of the variant `directed_hop` of the family `dispersion`, bound to its model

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

/-- `obligation_Italiano2022Directed_directed_hop_0` at the variant's model `model_directed_hop`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Italiano2022Directed_directed_hop_0_at_model : Prop :=
  obligation_Italiano2022Directed_directed_hop_0 (M := model_directed_hop) (hassumptions := model_directed_hop_assumptions)

theorem obligation_Italiano2022Directed_directed_hop_0_at_model_iff : obligation_Italiano2022Directed_directed_hop_0_at_model ↔
    obligation_Italiano2022Directed_directed_hop_0 (M := model_directed_hop) (hassumptions := model_directed_hop_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Italiano2022Directed_directed_hop_0` at the variant's model `model_directed_hop`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Italiano2022Directed_directed_hop_0_at_model : Prop :=
  obligation_lb_Italiano2022Directed_directed_hop_0 (M := model_directed_hop) (hassumptions := model_directed_hop_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start)

theorem obligation_lb_Italiano2022Directed_directed_hop_0_at_model_iff : obligation_lb_Italiano2022Directed_directed_hop_0_at_model ↔
    obligation_lb_Italiano2022Directed_directed_hop_0 (M := model_directed_hop) (hassumptions := model_directed_hop_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Italiano2022Directed_directed_hop_0_at_model` has a member that `model_directed_hop` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Italiano2022Directed_directed_hop_0_at_model_inhabited : Prop :=
  ∃ alg : model_directed_hop.Algo, ∃ w : model_directed_hop.World, model_directed_hop.admits alg w ∧ (fun w => MobilityMatters.Graphs.Rooted w.start) w

/-- `obligation_lb_Italiano2022Directed_directed_hop_1` at the variant's model `model_directed_hop`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Italiano2022Directed_directed_hop_1_at_model : Prop :=
  obligation_lb_Italiano2022Directed_directed_hop_1 (M := model_directed_hop) (hassumptions := model_directed_hop_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start)

theorem obligation_lb_Italiano2022Directed_directed_hop_1_at_model_iff : obligation_lb_Italiano2022Directed_directed_hop_1_at_model ↔
    obligation_lb_Italiano2022Directed_directed_hop_1 (M := model_directed_hop) (hassumptions := model_directed_hop_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Italiano2022Directed_directed_hop_1_at_model` has a member that `model_directed_hop` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Italiano2022Directed_directed_hop_1_at_model_inhabited : Prop :=
  ∃ alg : model_directed_hop.Algo, ∃ w : model_directed_hop.World, model_directed_hop.admits alg w ∧ (fun w => MobilityMatters.Graphs.Rooted w.start) w

/-- `obligation_lb_Italiano2022Directed_directed_hop_2` at the reviewed model `model_directed_hop_outside`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Italiano2022Directed_directed_hop_2_at_model : Prop :=
  obligation_lb_Italiano2022Directed_directed_hop_2 (M := model_directed_hop_outside) (hassumptions := (model_directed_hop_outside_assumptions.trans model_directed_hop_assumptions))

theorem obligation_lb_Italiano2022Directed_directed_hop_2_at_model_iff : obligation_lb_Italiano2022Directed_directed_hop_2_at_model ↔
    obligation_lb_Italiano2022Directed_directed_hop_2 (M := model_directed_hop_outside) (hassumptions := (model_directed_hop_outside_assumptions.trans model_directed_hop_assumptions)) :=
  Iff.rfl

/-- `obligation_lb_Italiano2022Directed_directed_hop_3` at the variant's model `model_directed_hop`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Italiano2022Directed_directed_hop_3_at_model : Prop :=
  obligation_lb_Italiano2022Directed_directed_hop_3 (M := model_directed_hop) (hassumptions := model_directed_hop_assumptions)

theorem obligation_lb_Italiano2022Directed_directed_hop_3_at_model_iff : obligation_lb_Italiano2022Directed_directed_hop_3_at_model ↔
    obligation_lb_Italiano2022Directed_directed_hop_3 (M := model_directed_hop) (hassumptions := model_directed_hop_assumptions) :=
  Iff.rfl

end Claims.dispersion
