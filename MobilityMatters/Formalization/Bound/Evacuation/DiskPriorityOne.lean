module

public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskPriorityOne

@[expose] public section

/-!
# The rows of the variant `disk_priority_one` of the family `evacuation`, bound to its model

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

/-- `obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0` at the variant's model `model_disk_priority_one`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0_at_model : Prop :=
  obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0 (M := model_disk_priority_one) (hassumptions := model_disk_priority_one_assumptions)

theorem obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0_at_model_iff : obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0_at_model ↔
    obligation_Czyzowicz2018GodSaveQueen_disk_priority_one_0 (M := model_disk_priority_one) (hassumptions := model_disk_priority_one_assumptions) :=
  Iff.rfl

/-- `obligation_Georgiou2025WeightedDisk_disk_priority_one_1` at the variant's model `model_disk_priority_one`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Georgiou2025WeightedDisk_disk_priority_one_1_at_model : Prop :=
  obligation_Georgiou2025WeightedDisk_disk_priority_one_1 (M := model_disk_priority_one) (hassumptions := model_disk_priority_one_assumptions)

theorem obligation_Georgiou2025WeightedDisk_disk_priority_one_1_at_model_iff : obligation_Georgiou2025WeightedDisk_disk_priority_one_1_at_model ↔
    obligation_Georgiou2025WeightedDisk_disk_priority_one_1 (M := model_disk_priority_one) (hassumptions := model_disk_priority_one_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0` at the variant's model `model_disk_priority_one`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0_at_model : Prop :=
  obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0 (M := model_disk_priority_one) (hassumptions := model_disk_priority_one_assumptions)

theorem obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0_at_model_iff : obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0_at_model ↔
    obligation_lb_Georgiou2025WeightedDisk_disk_priority_one_0 (M := model_disk_priority_one) (hassumptions := model_disk_priority_one_assumptions) :=
  Iff.rfl

end Claims.evacuation
