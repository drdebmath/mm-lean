module

public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoF2f

@[expose] public section

/-!
# The rows of the variant `disk_two_f2f` of the family `evacuation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.evacuation

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation.Models

/-- `obligation_Czyzowicz2014Evacuating_disk_two_f2f_0` at the variant's model `model_disk_two_f2f`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2014Evacuating_disk_two_f2f_0_at_model : Prop :=
  obligation_Czyzowicz2014Evacuating_disk_two_f2f_0 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions)

theorem obligation_Czyzowicz2014Evacuating_disk_two_f2f_0_at_model_iff : obligation_Czyzowicz2014Evacuating_disk_two_f2f_0_at_model ↔
    obligation_Czyzowicz2014Evacuating_disk_two_f2f_0 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions) :=
  Iff.rfl

/-- `obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1` at the variant's model `model_disk_two_f2f`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1_at_model : Prop :=
  obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions)

theorem obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1_at_model_iff : obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1_at_model ↔
    obligation_Czyzowicz2020FaceToFace_disk_two_f2f_1 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions) :=
  Iff.rfl

/-- `obligation_Brandt2017Collaboration_disk_two_f2f_2` at the variant's model `model_disk_two_f2f`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Brandt2017Collaboration_disk_two_f2f_2_at_model : Prop :=
  obligation_Brandt2017Collaboration_disk_two_f2f_2 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions)

theorem obligation_Brandt2017Collaboration_disk_two_f2f_2_at_model_iff : obligation_Brandt2017Collaboration_disk_two_f2f_2_at_model ↔
    obligation_Brandt2017Collaboration_disk_two_f2f_2 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions) :=
  Iff.rfl

/-- `obligation_Disser2019Second_disk_two_f2f_3` at the variant's model `model_disk_two_f2f`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Disser2019Second_disk_two_f2f_3_at_model : Prop :=
  obligation_Disser2019Second_disk_two_f2f_3 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions)

theorem obligation_Disser2019Second_disk_two_f2f_3_at_model_iff : obligation_Disser2019Second_disk_two_f2f_3_at_model ↔
    obligation_Disser2019Second_disk_two_f2f_3 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0` at the variant's model `model_disk_two_f2f`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0_at_model : Prop :=
  obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions)

theorem obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0_at_model_iff : obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0_at_model ↔
    obligation_lb_Czyzowicz2020FaceToFace_disk_two_f2f_0 (M := model_disk_two_f2f) (hassumptions := model_disk_two_f2f_assumptions) :=
  Iff.rfl

end Claims.evacuation
