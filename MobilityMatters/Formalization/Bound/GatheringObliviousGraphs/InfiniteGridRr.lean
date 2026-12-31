module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.InfiniteGridRr

@[expose] public section

/-!
# The rows of the variant `infinite_grid_rr` of the family `gathering-oblivious-graphs`, bound to its model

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

/-- `obligation_Cicerone2025Gathering_infinite_grid_rr_0` at the variant's model `model_infinite_grid_rr`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cicerone2025Gathering_infinite_grid_rr_0_at_model : Prop :=
  obligation_Cicerone2025Gathering_infinite_grid_rr_0 (M := model_infinite_grid_rr) (hassumptions := model_infinite_grid_rr_assumptions)
    (instances := MobilityMatters.Assemble.ObliviousGraphGathering.notUST)

theorem obligation_Cicerone2025Gathering_infinite_grid_rr_0_at_model_iff : obligation_Cicerone2025Gathering_infinite_grid_rr_0_at_model ↔
    obligation_Cicerone2025Gathering_infinite_grid_rr_0 (M := model_infinite_grid_rr) (hassumptions := model_infinite_grid_rr_assumptions)
    (instances := MobilityMatters.Assemble.ObliviousGraphGathering.notUST) :=
  Iff.rfl

/-- The class of instances of `obligation_Cicerone2025Gathering_infinite_grid_rr_0_at_model` has a member that `model_infinite_grid_rr` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Cicerone2025Gathering_infinite_grid_rr_0_at_model_inhabited : Prop :=
  ∃ alg : model_infinite_grid_rr.Algo, ∃ w : model_infinite_grid_rr.World, model_infinite_grid_rr.admits alg w ∧ (MobilityMatters.Assemble.ObliviousGraphGathering.notUST) w

/-- `obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0` at the variant's model `model_infinite_grid_rr`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0_at_model : Prop :=
  obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0 (M := model_infinite_grid_rr) (hassumptions := model_infinite_grid_rr_assumptions)
    (ι := Option (Finset (ℤ × ℤ)))
    (instances := occClass_infinite_grid_rr)

theorem obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0_at_model_iff : obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0_at_model ↔
    obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0 (M := model_infinite_grid_rr) (hassumptions := model_infinite_grid_rr_assumptions)
    (ι := Option (Finset (ℤ × ℤ)))
    (instances := occClass_infinite_grid_rr) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0_at_model` has a member that `model_infinite_grid_rr` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0_at_model_inhabited : Prop :=
  ∃ i : Option (Finset (ℤ × ℤ)), ∃ alg : model_infinite_grid_rr.Algo, ∃ w : model_infinite_grid_rr.World, model_infinite_grid_rr.admits alg w ∧ (occClass_infinite_grid_rr) i w

/-- `obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1` at the variant's model `model_infinite_grid_rr`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1_at_model : Prop :=
  obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1 (M := model_infinite_grid_rr) (hassumptions := model_infinite_grid_rr_assumptions)

theorem obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1_at_model_iff : obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1_at_model ↔
    obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1 (M := model_infinite_grid_rr) (hassumptions := model_infinite_grid_rr_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_infinite_grid_rr` at the variant's model `model_infinite_grid_rr`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_infinite_grid_rr_at_model : Prop :=
  obligation_optimal_time_infinite_grid_rr (M := model_infinite_grid_rr) (hassumptions := model_infinite_grid_rr_assumptions)
    (instances := MobilityMatters.Assemble.ObliviousGraphGathering.notUST)

theorem obligation_optimal_time_infinite_grid_rr_at_model_iff : obligation_optimal_time_infinite_grid_rr_at_model ↔
    obligation_optimal_time_infinite_grid_rr (M := model_infinite_grid_rr) (hassumptions := model_infinite_grid_rr_assumptions)
    (instances := MobilityMatters.Assemble.ObliviousGraphGathering.notUST) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_time_infinite_grid_rr_at_model` has a member that `model_infinite_grid_rr` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_time_infinite_grid_rr_at_model_inhabited : Prop :=
  ∃ alg : model_infinite_grid_rr.Algo, ∃ w : model_infinite_grid_rr.World, model_infinite_grid_rr.admits alg w ∧ (MobilityMatters.Assemble.ObliviousGraphGathering.notUST) w

end Claims.gathering_oblivious_graphs
