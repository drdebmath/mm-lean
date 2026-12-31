module

public import MobilityMatters.Survey.PartitioningPlane.Models.Assumptions.KEpf
public import MobilityMatters.Survey.PartitioningPlane.StartClass

@[expose] public section

/-!
# The rows of the variant `k_epf` of the family `partitioning-plane`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.partitioning_plane

open MobilityMatters.Formalization
open MobilityMatters.Survey.PartitioningPlane.Models

/-- `obligation_Bhagat2021kCircle_k_epf_0` at the variant's model `model_k_epf`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bhagat2021kCircle_k_epf_0_at_model : Prop :=
  obligation_Bhagat2021kCircle_k_epf_0 (M := model_k_epf) (hassumptions := model_k_epf_assumptions)
    (ι := {g : ℕ // 0 < g})
    (instances := fun g w => ¬ MobilityMatters.Survey.PartitioningPlane.IsI5Odd w.1 ∧ w.1.1 / Multiset.card w.1.2.pattern = g.1)

theorem obligation_Bhagat2021kCircle_k_epf_0_at_model_iff : obligation_Bhagat2021kCircle_k_epf_0_at_model ↔
    obligation_Bhagat2021kCircle_k_epf_0 (M := model_k_epf) (hassumptions := model_k_epf_assumptions)
    (ι := {g : ℕ // 0 < g})
    (instances := fun g w => ¬ MobilityMatters.Survey.PartitioningPlane.IsI5Odd w.1 ∧ w.1.1 / Multiset.card w.1.2.pattern = g.1) :=
  Iff.rfl

/-- The class of instances of `obligation_Bhagat2021kCircle_k_epf_0_at_model` has a member that `model_k_epf` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Bhagat2021kCircle_k_epf_0_at_model_inhabited : Prop :=
  ∃ i : {g : ℕ // 0 < g}, ∃ alg : model_k_epf.Algo, ∃ w : model_k_epf.World, model_k_epf.admits alg w ∧ (fun g w => ¬ MobilityMatters.Survey.PartitioningPlane.IsI5Odd w.1 ∧ w.1.1 / Multiset.card w.1.2.pattern = g.1) i w

/-- `obligation_optimal_colours_k_epf` at the variant's model `model_k_epf`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_k_epf_at_model : Prop :=
  obligation_optimal_colours_k_epf (M := model_k_epf) (hassumptions := model_k_epf_assumptions)
    (ι := {g : ℕ // 0 < g})
    (instances := fun g w => ¬ MobilityMatters.Survey.PartitioningPlane.IsI5Odd w.1 ∧ w.1.1 / Multiset.card w.1.2.pattern = g.1)

theorem obligation_optimal_colours_k_epf_at_model_iff : obligation_optimal_colours_k_epf_at_model ↔
    obligation_optimal_colours_k_epf (M := model_k_epf) (hassumptions := model_k_epf_assumptions)
    (ι := {g : ℕ // 0 < g})
    (instances := fun g w => ¬ MobilityMatters.Survey.PartitioningPlane.IsI5Odd w.1 ∧ w.1.1 / Multiset.card w.1.2.pattern = g.1) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_colours_k_epf_at_model` has a member that `model_k_epf` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_colours_k_epf_at_model_inhabited : Prop :=
  ∃ i : {g : ℕ // 0 < g}, ∃ alg : model_k_epf.Algo, ∃ w : model_k_epf.World, model_k_epf.admits alg w ∧ (fun g w => ¬ MobilityMatters.Survey.PartitioningPlane.IsI5Odd w.1 ∧ w.1.1 / Multiset.card w.1.2.pattern = g.1) i w

end Claims.partitioning_plane
