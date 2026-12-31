module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.Crash
public import MobilityMatters.Survey.Gathering.FaultContracts

@[expose] public section

/-!
# The rows of the variant `crash` of the family `gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- `obligation_Pattanayak2019Crash_crash_3` at the variant's model `model_crash`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pattanayak2019Crash_crash_3_at_model : Prop :=
  obligation_Pattanayak2019Crash_crash_3 (M := model_crash) (hassumptions := model_crash_assumptions)
    (instances := fun w => MobilityMatters.Survey.Gathering.FaultContracts.legalCrashStart w.1.2.start)

theorem obligation_Pattanayak2019Crash_crash_3_at_model_iff : obligation_Pattanayak2019Crash_crash_3_at_model ↔
    obligation_Pattanayak2019Crash_crash_3 (M := model_crash) (hassumptions := model_crash_assumptions)
    (instances := fun w => MobilityMatters.Survey.Gathering.FaultContracts.legalCrashStart w.1.2.start) :=
  Iff.rfl

/-- The class of instances of `obligation_Pattanayak2019Crash_crash_3_at_model` has a member that `model_crash` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Pattanayak2019Crash_crash_3_at_model_inhabited : Prop :=
  ∃ alg : model_crash.Algo, ∃ w : model_crash.World, model_crash.admits alg w ∧ (fun w => MobilityMatters.Survey.Gathering.FaultContracts.legalCrashStart w.1.2.start) w

/-- `obligation_lb_Pattanayak2019Crash_crash_0` at the variant's model `model_crash`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2019Crash_crash_0_at_model : Prop :=
  obligation_lb_Pattanayak2019Crash_crash_0 (M := model_crash) (hassumptions := model_crash_assumptions)
    (instances := fun w => 2 ≤ ((Finset.univ.image w.1.2.start).filter fun p =>
      2 ≤ (Finset.univ.filter fun i => w.1.2.start i = p).card).card)

theorem obligation_lb_Pattanayak2019Crash_crash_0_at_model_iff : obligation_lb_Pattanayak2019Crash_crash_0_at_model ↔
    obligation_lb_Pattanayak2019Crash_crash_0 (M := model_crash) (hassumptions := model_crash_assumptions)
    (instances := fun w => 2 ≤ ((Finset.univ.image w.1.2.start).filter fun p =>
      2 ≤ (Finset.univ.filter fun i => w.1.2.start i = p).card).card) :=
  Iff.rfl

/-- The class of instances of `obligation_lb_Pattanayak2019Crash_crash_0_at_model` has a member that `model_crash` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_lb_Pattanayak2019Crash_crash_0_at_model_inhabited : Prop :=
  ∃ alg : model_crash.Algo, ∃ w : model_crash.World, model_crash.admits alg w ∧ (fun w => 2 ≤ ((Finset.univ.image w.1.2.start).filter fun p =>
      2 ≤ (Finset.univ.filter fun i => w.1.2.start i = p).card).card) w

/-- `obligation_optimal_colours_crash` at the variant's model `model_crash`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_crash_at_model : Prop :=
  obligation_optimal_colours_crash (M := model_crash) (hassumptions := model_crash_assumptions)
    (instances := fun w => MobilityMatters.Survey.Gathering.FaultContracts.legalCrashStart w.1.2.start)

theorem obligation_optimal_colours_crash_at_model_iff : obligation_optimal_colours_crash_at_model ↔
    obligation_optimal_colours_crash (M := model_crash) (hassumptions := model_crash_assumptions)
    (instances := fun w => MobilityMatters.Survey.Gathering.FaultContracts.legalCrashStart w.1.2.start) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_colours_crash_at_model` has a member that `model_crash` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_colours_crash_at_model_inhabited : Prop :=
  ∃ alg : model_crash.Algo, ∃ w : model_crash.World, model_crash.admits alg w ∧ (fun w => MobilityMatters.Survey.Gathering.FaultContracts.legalCrashStart w.1.2.start) w

end Claims.gathering
