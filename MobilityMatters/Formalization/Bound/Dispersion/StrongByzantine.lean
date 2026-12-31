module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.StrongByzantine

@[expose] public section

/-!
# The rows of the variant `strong_byzantine` of the family `dispersion`, bound to its model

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

/-- `obligation_Molla2021ByzantineGraphs_strong_byzantine_0` at the variant's model `model_strong_byzantine`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model : Prop :=
  obligation_Molla2021ByzantineGraphs_strong_byzantine_0 (M := model_strong_byzantine) (hassumptions := model_strong_byzantine_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start)

theorem obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model_iff : obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model ↔
    obligation_Molla2021ByzantineGraphs_strong_byzantine_0 (M := model_strong_byzantine) (hassumptions := model_strong_byzantine_assumptions)
    (instances := fun w => MobilityMatters.Graphs.Rooted w.start) :=
  Iff.rfl

/-- The class of instances of `obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model` has a member that `model_strong_byzantine` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Molla2021ByzantineGraphs_strong_byzantine_0_at_model_inhabited : Prop :=
  ∃ alg : model_strong_byzantine.Algo, ∃ w : model_strong_byzantine.World, model_strong_byzantine.admits alg w ∧ (fun w => MobilityMatters.Graphs.Rooted w.start) w

/-- `obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0` at the variant's model `model_strong_byzantine`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_at_model : Prop :=
  obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0 (M := model_strong_byzantine) (hassumptions := model_strong_byzantine_assumptions)

theorem obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_at_model_iff : obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0_at_model ↔
    obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0 (M := model_strong_byzantine) (hassumptions := model_strong_byzantine_assumptions) :=
  Iff.rfl

end Claims.dispersion
