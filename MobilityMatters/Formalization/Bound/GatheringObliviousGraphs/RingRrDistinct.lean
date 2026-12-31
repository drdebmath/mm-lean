module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.RingRrDistinct

@[expose] public section

/-!
# The rows of the variant `ring_rr_distinct` of the family `gathering-oblivious-graphs`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering_oblivious_graphs

open MobilityMatters.Formalization
open MobilityMatters.Survey.GatheringObliviousGraphs.Models

/-- `obligation_Navarra2025Oblivious_ring_rr_distinct_0` at the variant's model `model_ring_rr_distinct`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Navarra2025Oblivious_ring_rr_distinct_0_at_model : Prop :=
  obligation_Navarra2025Oblivious_ring_rr_distinct_0 (M := model_ring_rr_distinct) (hassumptions := model_ring_rr_distinct_assumptions)
    (instances := solvableStart_ring_rr_distinct)

theorem obligation_Navarra2025Oblivious_ring_rr_distinct_0_at_model_iff : obligation_Navarra2025Oblivious_ring_rr_distinct_0_at_model ↔
    obligation_Navarra2025Oblivious_ring_rr_distinct_0 (M := model_ring_rr_distinct) (hassumptions := model_ring_rr_distinct_assumptions)
    (instances := solvableStart_ring_rr_distinct) :=
  Iff.rfl

/-- The class of instances of `obligation_Navarra2025Oblivious_ring_rr_distinct_0_at_model` has a member that `model_ring_rr_distinct` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Navarra2025Oblivious_ring_rr_distinct_0_at_model_inhabited : Prop :=
  ∃ alg : model_ring_rr_distinct.Algo, ∃ w : model_ring_rr_distinct.World, model_ring_rr_distinct.admits alg w ∧ (solvableStart_ring_rr_distinct) w

/-- `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0` at the variant's model `model_ring_rr_distinct`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0_at_model : Prop :=
  obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0 (M := model_ring_rr_distinct) (hassumptions := model_ring_rr_distinct_assumptions)
    (instances := unsolvableStart_ring_rr_distinct)

theorem obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0_at_model_iff : obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0_at_model ↔
    obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0 (M := model_ring_rr_distinct) (hassumptions := model_ring_rr_distinct_assumptions)
    (instances := unsolvableStart_ring_rr_distinct) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0_at_model` has a member that `model_ring_rr_distinct` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Navarra2025Oblivious_ring_rr_distinct_0_at_model_inhabited : Prop :=
  ∃ alg : model_ring_rr_distinct.Algo, ∃ w : model_ring_rr_distinct.World, model_ring_rr_distinct.admits alg w ∧ (unsolvableStart_ring_rr_distinct) w

/-- `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1` at the variant's model `model_ring_rr_distinct`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1_at_model : Prop :=
  obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1 (M := model_ring_rr_distinct) (hassumptions := model_ring_rr_distinct_assumptions)
    (instances := solvableStart_ring_rr_distinct)

theorem obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1_at_model_iff : obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1_at_model ↔
    obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1 (M := model_ring_rr_distinct) (hassumptions := model_ring_rr_distinct_assumptions)
    (instances := solvableStart_ring_rr_distinct) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1_at_model` has a member that `model_ring_rr_distinct` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Navarra2025Oblivious_ring_rr_distinct_1_at_model_inhabited : Prop :=
  ∃ alg : model_ring_rr_distinct.Algo, ∃ w : model_ring_rr_distinct.World, model_ring_rr_distinct.admits alg w ∧ (solvableStart_ring_rr_distinct) w

/-- `obligation_optimal_time_ring_rr_distinct` at the variant's model `model_ring_rr_distinct`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_ring_rr_distinct_at_model : Prop :=
  obligation_optimal_time_ring_rr_distinct (M := model_ring_rr_distinct) (hassumptions := model_ring_rr_distinct_assumptions)
    (instances := solvableStart_ring_rr_distinct)

theorem obligation_optimal_time_ring_rr_distinct_at_model_iff : obligation_optimal_time_ring_rr_distinct_at_model ↔
    obligation_optimal_time_ring_rr_distinct (M := model_ring_rr_distinct) (hassumptions := model_ring_rr_distinct_assumptions)
    (instances := solvableStart_ring_rr_distinct) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_time_ring_rr_distinct_at_model` has a member that `model_ring_rr_distinct` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_time_ring_rr_distinct_at_model_inhabited : Prop :=
  ∃ alg : model_ring_rr_distinct.Algo, ∃ w : model_ring_rr_distinct.World, model_ring_rr_distinct.admits alg w ∧ (solvableStart_ring_rr_distinct) w

end Claims.gathering_oblivious_graphs
