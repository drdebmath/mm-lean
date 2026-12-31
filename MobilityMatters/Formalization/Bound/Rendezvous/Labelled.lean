module

public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Labelled
public import MobilityMatters.Survey.Rendezvous.Shared.StartupVariants

@[expose] public section

/-!
# The rows of the variant `labelled` of the family `rendezvous`, bound to its model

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

/-- `obligation_Dessmark2006Deterministic_labelled_0` at the reviewed model `MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup`: a proof counts for the row only with this statement (`accept.py`).  An agent appears only at its start round: before it, it is not seen and not met ([Dessmark2006Deterministic] §1.1, [Pattanayak2026Rendezvous] §1.2). -/
def obligation_Dessmark2006Deterministic_labelled_0_at_model : Prop :=
  obligation_Dessmark2006Deterministic_labelled_0 (M := MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup) (hassumptions := MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup_assumptions)

theorem obligation_Dessmark2006Deterministic_labelled_0_at_model_iff : obligation_Dessmark2006Deterministic_labelled_0_at_model ↔
    obligation_Dessmark2006Deterministic_labelled_0 (M := MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup) (hassumptions := MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup_assumptions) :=
  Iff.rfl

/-- `obligation_Kowalski2008Meet_labelled_1` at the variant's model `model_labelled`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kowalski2008Meet_labelled_1_at_model : Prop :=
  obligation_Kowalski2008Meet_labelled_1 (M := model_labelled) (hassumptions := model_labelled_assumptions)

theorem obligation_Kowalski2008Meet_labelled_1_at_model_iff : obligation_Kowalski2008Meet_labelled_1_at_model ↔
    obligation_Kowalski2008Meet_labelled_1 (M := model_labelled) (hassumptions := model_labelled_assumptions) :=
  Iff.rfl

/-- `obligation_Kowalski2008Meet_labelled_1` at the generated sibling `model_labelled_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kowalski2008Meet_labelled_1_at_model_labelled_bounded_labels : Prop :=
  obligation_Kowalski2008Meet_labelled_1 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions)

theorem obligation_Kowalski2008Meet_labelled_1_at_model_labelled_bounded_labels_iff : obligation_Kowalski2008Meet_labelled_1_at_model_labelled_bounded_labels ↔
    obligation_Kowalski2008Meet_labelled_1 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_TaShma2014Deterministic_labelled_2` at the variant's model `model_labelled`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_TaShma2014Deterministic_labelled_2_at_model : Prop :=
  obligation_TaShma2014Deterministic_labelled_2 (M := model_labelled) (hassumptions := model_labelled_assumptions)

theorem obligation_TaShma2014Deterministic_labelled_2_at_model_iff : obligation_TaShma2014Deterministic_labelled_2_at_model ↔
    obligation_TaShma2014Deterministic_labelled_2 (M := model_labelled) (hassumptions := model_labelled_assumptions) :=
  Iff.rfl

/-- `obligation_TaShma2014Deterministic_labelled_2` at the generated sibling `model_labelled_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_TaShma2014Deterministic_labelled_2_at_model_labelled_bounded_labels : Prop :=
  obligation_TaShma2014Deterministic_labelled_2 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions)

theorem obligation_TaShma2014Deterministic_labelled_2_at_model_labelled_bounded_labels_iff : obligation_TaShma2014Deterministic_labelled_2_at_model_labelled_bounded_labels ↔
    obligation_TaShma2014Deterministic_labelled_2 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_Pattanayak2026Rendezvous_labelled_3` at the reviewed model `MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup`: a proof counts for the row only with this statement (`accept.py`).  An agent appears only at its start round: before it, it is not seen and not met ([Dessmark2006Deterministic] §1.1, [Pattanayak2026Rendezvous] §1.2). -/
def obligation_Pattanayak2026Rendezvous_labelled_3_at_model : Prop :=
  obligation_Pattanayak2026Rendezvous_labelled_3 (M := MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup) (hassumptions := MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup_assumptions)

theorem obligation_Pattanayak2026Rendezvous_labelled_3_at_model_iff : obligation_Pattanayak2026Rendezvous_labelled_3_at_model ↔
    obligation_Pattanayak2026Rendezvous_labelled_3 (M := MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup) (hassumptions := MobilityMatters.Survey.Rendezvous.LabelledStartup.model_labelled_startup_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Pattanayak2026Rendezvous_labelled_0` at the variant's model `model_labelled`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model : Prop :=
  obligation_lb_Pattanayak2026Rendezvous_labelled_0 (M := model_labelled) (hassumptions := model_labelled_assumptions)

theorem obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model_iff : obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model ↔
    obligation_lb_Pattanayak2026Rendezvous_labelled_0 (M := model_labelled) (hassumptions := model_labelled_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Pattanayak2026Rendezvous_labelled_0` at the generated sibling `model_labelled_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model_labelled_bounded_labels : Prop :=
  obligation_lb_Pattanayak2026Rendezvous_labelled_0 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions)

theorem obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model_labelled_bounded_labels_iff : obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model_labelled_bounded_labels ↔
    obligation_lb_Pattanayak2026Rendezvous_labelled_0 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Pattanayak2026Rendezvous_labelled_1` at the variant's model `model_labelled`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2026Rendezvous_labelled_1_at_model : Prop :=
  obligation_lb_Pattanayak2026Rendezvous_labelled_1 (M := model_labelled) (hassumptions := model_labelled_assumptions)

theorem obligation_lb_Pattanayak2026Rendezvous_labelled_1_at_model_iff : obligation_lb_Pattanayak2026Rendezvous_labelled_1_at_model ↔
    obligation_lb_Pattanayak2026Rendezvous_labelled_1 (M := model_labelled) (hassumptions := model_labelled_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Pattanayak2026Rendezvous_labelled_1` at the generated sibling `model_labelled_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2026Rendezvous_labelled_1_at_model_labelled_bounded_labels : Prop :=
  obligation_lb_Pattanayak2026Rendezvous_labelled_1 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions)

theorem obligation_lb_Pattanayak2026Rendezvous_labelled_1_at_model_labelled_bounded_labels_iff : obligation_lb_Pattanayak2026Rendezvous_labelled_1_at_model_labelled_bounded_labels ↔
    obligation_lb_Pattanayak2026Rendezvous_labelled_1 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dessmark2006Deterministic_labelled_2` at the variant's model `model_labelled`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dessmark2006Deterministic_labelled_2_at_model : Prop :=
  obligation_lb_Dessmark2006Deterministic_labelled_2 (M := model_labelled) (hassumptions := model_labelled_assumptions)

theorem obligation_lb_Dessmark2006Deterministic_labelled_2_at_model_iff : obligation_lb_Dessmark2006Deterministic_labelled_2_at_model ↔
    obligation_lb_Dessmark2006Deterministic_labelled_2 (M := model_labelled) (hassumptions := model_labelled_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dessmark2006Deterministic_labelled_2` at the generated sibling `model_labelled_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dessmark2006Deterministic_labelled_2_at_model_labelled_bounded_labels : Prop :=
  obligation_lb_Dessmark2006Deterministic_labelled_2 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions)

theorem obligation_lb_Dessmark2006Deterministic_labelled_2_at_model_labelled_bounded_labels_iff : obligation_lb_Dessmark2006Deterministic_labelled_2_at_model_labelled_bounded_labels ↔
    obligation_lb_Dessmark2006Deterministic_labelled_2 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dessmark2006Deterministic_labelled_3` at the variant's model `model_labelled`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dessmark2006Deterministic_labelled_3_at_model : Prop :=
  obligation_lb_Dessmark2006Deterministic_labelled_3 (M := model_labelled) (hassumptions := model_labelled_assumptions)

theorem obligation_lb_Dessmark2006Deterministic_labelled_3_at_model_iff : obligation_lb_Dessmark2006Deterministic_labelled_3_at_model ↔
    obligation_lb_Dessmark2006Deterministic_labelled_3 (M := model_labelled) (hassumptions := model_labelled_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dessmark2006Deterministic_labelled_3` at the generated sibling `model_labelled_bounded_labels`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dessmark2006Deterministic_labelled_3_at_model_labelled_bounded_labels : Prop :=
  obligation_lb_Dessmark2006Deterministic_labelled_3 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions)

theorem obligation_lb_Dessmark2006Deterministic_labelled_3_at_model_labelled_bounded_labels_iff : obligation_lb_Dessmark2006Deterministic_labelled_3_at_model_labelled_bounded_labels ↔
    obligation_lb_Dessmark2006Deterministic_labelled_3 (M := model_labelled_bounded_labels) (hassumptions := model_labelled_bounded_labels_assumptions) :=
  Iff.rfl

end Claims.rendezvous
