module

public import MobilityMatters.Survey.KGrouping.Models.Assumptions.NoCompass
public import MobilityMatters.Survey.KGrouping.NoCompassRows

@[expose] public section

/-!
# The rows of the variant `no_compass` of the family `k-grouping`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.k_grouping

open MobilityMatters.Formalization
open MobilityMatters.Survey.KGrouping.Models

/-- `obligation_lb_Efrima2009Partition_no_compass_0` at the variant's model `model_no_compass`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Efrima2009Partition_no_compass_0_at_model : Prop :=
  obligation_lb_Efrima2009Partition_no_compass_0 (M := model_no_compass) (hassumptions := model_no_compass_assumptions)
    (instances := MobilityMatters.Survey.KGrouping.NoCompassRows.instances)

theorem obligation_lb_Efrima2009Partition_no_compass_0_at_model_iff : obligation_lb_Efrima2009Partition_no_compass_0_at_model ↔
    obligation_lb_Efrima2009Partition_no_compass_0 (M := model_no_compass) (hassumptions := model_no_compass_assumptions)
    (instances := MobilityMatters.Survey.KGrouping.NoCompassRows.instances) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Efrima2009Partition_no_compass_0_at_model` has a member that `model_no_compass` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Efrima2009Partition_no_compass_0_at_model_inhabited : Prop :=
  ∃ alg : model_no_compass.Algo, ∃ w : model_no_compass.World, model_no_compass.admits alg w ∧ (MobilityMatters.Survey.KGrouping.NoCompassRows.instances) w

/-- `obligation_optimal_time_no_compass` at the variant's model `model_no_compass`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_no_compass_at_model : Prop :=
  obligation_optimal_time_no_compass (M := model_no_compass) (hassumptions := model_no_compass_assumptions)
    (instances := MobilityMatters.Survey.KGrouping.NoCompassRows.instances)

theorem obligation_optimal_time_no_compass_at_model_iff : obligation_optimal_time_no_compass_at_model ↔
    obligation_optimal_time_no_compass (M := model_no_compass) (hassumptions := model_no_compass_assumptions)
    (instances := MobilityMatters.Survey.KGrouping.NoCompassRows.instances) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_time_no_compass_at_model` has a member that `model_no_compass` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_time_no_compass_at_model_inhabited : Prop :=
  ∃ alg : model_no_compass.Algo, ∃ w : model_no_compass.World, model_no_compass.admits alg w ∧ (MobilityMatters.Survey.KGrouping.NoCompassRows.instances) w

end Claims.k_grouping
