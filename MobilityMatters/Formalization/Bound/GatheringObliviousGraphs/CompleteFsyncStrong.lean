module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.CompleteFsyncStrong

@[expose] public section

/-!
# The rows of the variant `complete_fsync_strong` of the family `gathering-oblivious-graphs`, bound to its model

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

/-- `obligation_Cicerone2021Gathering_complete_fsync_strong_0` at the variant's model `model_complete_fsync_strong`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cicerone2021Gathering_complete_fsync_strong_0_at_model : Prop :=
  obligation_Cicerone2021Gathering_complete_fsync_strong_0 (M := model_complete_fsync_strong) (hassumptions := model_complete_fsync_strong_assumptions)
    (instances := solvableStart_complete_fsync_strong)

theorem obligation_Cicerone2021Gathering_complete_fsync_strong_0_at_model_iff : obligation_Cicerone2021Gathering_complete_fsync_strong_0_at_model ↔
    obligation_Cicerone2021Gathering_complete_fsync_strong_0 (M := model_complete_fsync_strong) (hassumptions := model_complete_fsync_strong_assumptions)
    (instances := solvableStart_complete_fsync_strong) :=
  Iff.rfl

/-- The class of instances of `obligation_Cicerone2021Gathering_complete_fsync_strong_0_at_model` has a member that `model_complete_fsync_strong` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Cicerone2021Gathering_complete_fsync_strong_0_at_model_inhabited : Prop :=
  ∃ alg : model_complete_fsync_strong.Algo, ∃ w : model_complete_fsync_strong.World, model_complete_fsync_strong.admits alg w ∧ (solvableStart_complete_fsync_strong) w

/-- `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0` at the variant's model `model_complete_fsync_strong`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0_at_model : Prop :=
  obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0 (M := model_complete_fsync_strong) (hassumptions := model_complete_fsync_strong_assumptions)
    (instances := unsolvableStart_complete_fsync_strong)

theorem obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0_at_model_iff : obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0_at_model ↔
    obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0 (M := model_complete_fsync_strong) (hassumptions := model_complete_fsync_strong_assumptions)
    (instances := unsolvableStart_complete_fsync_strong) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0_at_model` has a member that `model_complete_fsync_strong` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0_at_model_inhabited : Prop :=
  ∃ alg : model_complete_fsync_strong.Algo, ∃ w : model_complete_fsync_strong.World, model_complete_fsync_strong.admits alg w ∧ (unsolvableStart_complete_fsync_strong) w

/-- `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1` at the variant's model `model_complete_fsync_strong`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1_at_model : Prop :=
  obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1 (M := model_complete_fsync_strong) (hassumptions := model_complete_fsync_strong_assumptions)
    (instances := fibStart_complete_fsync_strong)

theorem obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1_at_model_iff : obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1_at_model ↔
    obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1 (M := model_complete_fsync_strong) (hassumptions := model_complete_fsync_strong_assumptions)
    (instances := fibStart_complete_fsync_strong) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1_at_model` has a member that `model_complete_fsync_strong` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1_at_model_inhabited : Prop :=
  ∃ alg : model_complete_fsync_strong.Algo, ∃ w : model_complete_fsync_strong.World, model_complete_fsync_strong.admits alg w ∧ (fibStart_complete_fsync_strong) w

/-- `open_complete_fsync_strong_gathering_oblivious_graphs_0` at the variant's model `model_complete_fsync_strong`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def open_complete_fsync_strong_gathering_oblivious_graphs_0_at_model : Prop :=
  open_complete_fsync_strong_gathering_oblivious_graphs_0 (M := model_complete_fsync_strong) (hassumptions := model_complete_fsync_strong_assumptions)
    (instances := solvableStart_complete_fsync_strong)

theorem open_complete_fsync_strong_gathering_oblivious_graphs_0_at_model_iff : open_complete_fsync_strong_gathering_oblivious_graphs_0_at_model ↔
    open_complete_fsync_strong_gathering_oblivious_graphs_0 (M := model_complete_fsync_strong) (hassumptions := model_complete_fsync_strong_assumptions)
    (instances := solvableStart_complete_fsync_strong) :=
  Iff.rfl

/-- The class of instances of `open_complete_fsync_strong_gathering_oblivious_graphs_0_at_model` has a member that `model_complete_fsync_strong` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def open_complete_fsync_strong_gathering_oblivious_graphs_0_at_model_inhabited : Prop :=
  ∃ alg : model_complete_fsync_strong.Algo, ∃ w : model_complete_fsync_strong.World, model_complete_fsync_strong.admits alg w ∧ (solvableStart_complete_fsync_strong) w

end Claims.gathering_oblivious_graphs
