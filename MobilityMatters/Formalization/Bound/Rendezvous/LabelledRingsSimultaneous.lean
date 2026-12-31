module

public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledRingsSimultaneous

@[expose] public section

/-!
# The rows of the variant `labelled_rings_simultaneous` of the family `rendezvous`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.rendezvous

open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models

/-- `obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0` at the variant's model `model_labelled_rings_simultaneous`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model : Prop :=
  obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M := model_labelled_rings_simultaneous) (hassumptions := model_labelled_rings_simultaneous_assumptions)

theorem obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model_iff : obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model ↔
    obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M := model_labelled_rings_simultaneous) (hassumptions := model_labelled_rings_simultaneous_assumptions) :=
  Iff.rfl

/-- `obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0` at the generated sibling `model_labelled_rings_simultaneous_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model_labelled_rings_simultaneous_bounded_labels : Prop :=
  obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M := model_labelled_rings_simultaneous_bounded_labels) (hassumptions := model_labelled_rings_simultaneous_bounded_labels_assumptions)

theorem obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model_labelled_rings_simultaneous_bounded_labels_iff : obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model_labelled_rings_simultaneous_bounded_labels ↔
    obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M := model_labelled_rings_simultaneous_bounded_labels) (hassumptions := model_labelled_rings_simultaneous_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0` at the variant's model `model_labelled_rings_simultaneous`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model : Prop :=
  obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M := model_labelled_rings_simultaneous) (hassumptions := model_labelled_rings_simultaneous_assumptions)

theorem obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model_iff : obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model ↔
    obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M := model_labelled_rings_simultaneous) (hassumptions := model_labelled_rings_simultaneous_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0` at the generated sibling `model_labelled_rings_simultaneous_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model_labelled_rings_simultaneous_bounded_labels : Prop :=
  obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M := model_labelled_rings_simultaneous_bounded_labels) (hassumptions := model_labelled_rings_simultaneous_bounded_labels_assumptions)

theorem obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model_labelled_rings_simultaneous_bounded_labels_iff : obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0_at_model_labelled_rings_simultaneous_bounded_labels ↔
    obligation_lb_Dessmark2006Deterministic_labelled_rings_simultaneous_0 (M := model_labelled_rings_simultaneous_bounded_labels) (hassumptions := model_labelled_rings_simultaneous_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_labelled_rings_simultaneous` at the variant's model `model_labelled_rings_simultaneous`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_labelled_rings_simultaneous_at_model : Prop :=
  obligation_optimal_time_labelled_rings_simultaneous (M := model_labelled_rings_simultaneous) (hassumptions := model_labelled_rings_simultaneous_assumptions)

theorem obligation_optimal_time_labelled_rings_simultaneous_at_model_iff : obligation_optimal_time_labelled_rings_simultaneous_at_model ↔
    obligation_optimal_time_labelled_rings_simultaneous (M := model_labelled_rings_simultaneous) (hassumptions := model_labelled_rings_simultaneous_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_labelled_rings_simultaneous` at the generated sibling `model_labelled_rings_simultaneous_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_labelled_rings_simultaneous_at_model_labelled_rings_simultaneous_bounded_labels : Prop :=
  obligation_optimal_time_labelled_rings_simultaneous (M := model_labelled_rings_simultaneous_bounded_labels) (hassumptions := model_labelled_rings_simultaneous_bounded_labels_assumptions)

theorem obligation_optimal_time_labelled_rings_simultaneous_at_model_labelled_rings_simultaneous_bounded_labels_iff : obligation_optimal_time_labelled_rings_simultaneous_at_model_labelled_rings_simultaneous_bounded_labels ↔
    obligation_optimal_time_labelled_rings_simultaneous (M := model_labelled_rings_simultaneous_bounded_labels) (hassumptions := model_labelled_rings_simultaneous_bounded_labels_assumptions) :=
  Iff.rfl

end Claims.rendezvous
