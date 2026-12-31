module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.StationaryChirality

@[expose] public section

/-!
# The rows of the variant `stationary_chirality` of the family `leader-election-amoebots`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.leader_election_amoebots

open MobilityMatters.Formalization
open MobilityMatters.Survey.LeaderElectionAmoebots.Models

/-- `obligation_Bazzi2019Stationary_stationary_chirality_0` at the reviewed model `model_stationary_chirality_bazzi`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bazzi2019Stationary_stationary_chirality_0_at_model : Prop :=
  obligation_Bazzi2019Stationary_stationary_chirality_0 (M := model_stationary_chirality_bazzi) (hassumptions := model_stationary_chirality_bazzi_assumptions)

theorem obligation_Bazzi2019Stationary_stationary_chirality_0_at_model_iff : obligation_Bazzi2019Stationary_stationary_chirality_0_at_model ↔
    obligation_Bazzi2019Stationary_stationary_chirality_0 (M := model_stationary_chirality_bazzi) (hassumptions := model_stationary_chirality_bazzi_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bazzi2019Stationary_stationary_chirality_0` at the reviewed model `model_stationary_chirality_bazzi_fewer`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model : Prop :=
  obligation_lb_Bazzi2019Stationary_stationary_chirality_0 (M := model_stationary_chirality_bazzi_fewer) (hassumptions := model_stationary_chirality_bazzi_fewer_assumptions)
    (instances := MobilityMatters.Assemble.Matter.BazziStationaryRuntime.SymmetricStart)

theorem obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model_iff : obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model ↔
    obligation_lb_Bazzi2019Stationary_stationary_chirality_0 (M := model_stationary_chirality_bazzi_fewer) (hassumptions := model_stationary_chirality_bazzi_fewer_assumptions)
    (instances := MobilityMatters.Assemble.Matter.BazziStationaryRuntime.SymmetricStart) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model` has a member that `model_stationary_chirality_bazzi_fewer` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Bazzi2019Stationary_stationary_chirality_0_at_model_inhabited : Prop :=
  ∃ alg : model_stationary_chirality_bazzi_fewer.Algo, ∃ w : model_stationary_chirality_bazzi_fewer.World, model_stationary_chirality_bazzi_fewer.admits alg w ∧ (MobilityMatters.Assemble.Matter.BazziStationaryRuntime.SymmetricStart) w

end Claims.leader_election_amoebots
