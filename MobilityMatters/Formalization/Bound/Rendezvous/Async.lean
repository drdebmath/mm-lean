module

public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Async

@[expose] public section

/-!
# The rows of the variant `async` of the family `rendezvous`, bound to its model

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

/-- `deMarcoAsyncKnownBound` at the reviewed model `model_async_known_bound`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DeMarco2006Asynchronous_async_0_at_model : Prop :=
  deMarcoAsyncKnownBound (M := model_async_known_bound) (hassumptions := model_async_known_bound_assumptions)

theorem obligation_DeMarco2006Asynchronous_async_0_at_model_iff : obligation_DeMarco2006Asynchronous_async_0_at_model ↔
    deMarcoAsyncKnownBound (M := model_async_known_bound) (hassumptions := model_async_known_bound_assumptions) :=
  Iff.rfl

/-- `obligation_DeMarco2006Asynchronous_async_0` at the generated sibling `model_async_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DeMarco2006Asynchronous_async_0_at_model_async_bounded_labels : Prop :=
  obligation_DeMarco2006Asynchronous_async_0 (M := model_async_bounded_labels) (hassumptions := model_async_bounded_labels_assumptions)

theorem obligation_DeMarco2006Asynchronous_async_0_at_model_async_bounded_labels_iff : obligation_DeMarco2006Asynchronous_async_0_at_model_async_bounded_labels ↔
    obligation_DeMarco2006Asynchronous_async_0 (M := model_async_bounded_labels) (hassumptions := model_async_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_Czyzowicz2012Everywhere_async_1` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2012Everywhere_async_1_at_model : Prop :=
  obligation_Czyzowicz2012Everywhere_async_1 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Czyzowicz2012Everywhere_async_1_at_model_iff : obligation_Czyzowicz2012Everywhere_async_1_at_model ↔
    obligation_Czyzowicz2012Everywhere_async_1 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_Czyzowicz2012Everywhere_async_1` at the generated sibling `model_async_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2012Everywhere_async_1_at_model_async_bounded_labels : Prop :=
  obligation_Czyzowicz2012Everywhere_async_1 (M := model_async_bounded_labels) (hassumptions := model_async_bounded_labels_assumptions)

theorem obligation_Czyzowicz2012Everywhere_async_1_at_model_async_bounded_labels_iff : obligation_Czyzowicz2012Everywhere_async_1_at_model_async_bounded_labels ↔
    obligation_Czyzowicz2012Everywhere_async_1 (M := model_async_bounded_labels) (hassumptions := model_async_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_Dieudonne2015Polynomial_async_2` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dieudonne2015Polynomial_async_2_at_model : Prop :=
  obligation_Dieudonne2015Polynomial_async_2 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_Dieudonne2015Polynomial_async_2_at_model_iff : obligation_Dieudonne2015Polynomial_async_2_at_model ↔
    obligation_Dieudonne2015Polynomial_async_2 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_Dieudonne2015Polynomial_async_2` at the generated sibling `model_async_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dieudonne2015Polynomial_async_2_at_model_async_bounded_labels : Prop :=
  obligation_Dieudonne2015Polynomial_async_2 (M := model_async_bounded_labels) (hassumptions := model_async_bounded_labels_assumptions)

theorem obligation_Dieudonne2015Polynomial_async_2_at_model_async_bounded_labels_iff : obligation_Dieudonne2015Polynomial_async_2_at_model_async_bounded_labels ↔
    obligation_Dieudonne2015Polynomial_async_2 (M := model_async_bounded_labels) (hassumptions := model_async_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Pattanayak2026Rendezvous_async_0` at the variant's model `model_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2026Rendezvous_async_0_at_model : Prop :=
  obligation_lb_Pattanayak2026Rendezvous_async_0 (M := model_async) (hassumptions := model_async_assumptions)

theorem obligation_lb_Pattanayak2026Rendezvous_async_0_at_model_iff : obligation_lb_Pattanayak2026Rendezvous_async_0_at_model ↔
    obligation_lb_Pattanayak2026Rendezvous_async_0 (M := model_async) (hassumptions := model_async_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Pattanayak2026Rendezvous_async_0` at the generated sibling `model_async_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2026Rendezvous_async_0_at_model_async_bounded_labels : Prop :=
  obligation_lb_Pattanayak2026Rendezvous_async_0 (M := model_async_bounded_labels) (hassumptions := model_async_bounded_labels_assumptions)

theorem obligation_lb_Pattanayak2026Rendezvous_async_0_at_model_async_bounded_labels_iff : obligation_lb_Pattanayak2026Rendezvous_async_0_at_model_async_bounded_labels ↔
    obligation_lb_Pattanayak2026Rendezvous_async_0 (M := model_async_bounded_labels) (hassumptions := model_async_bounded_labels_assumptions) :=
  Iff.rfl

end Claims.rendezvous
