module

public import MobilityMatters.Survey.MutualVisibility.Models.Assumptions.FatFsync

@[expose] public section

/-!
# The rows of the variant `fat_fsync` of the family `mutual-visibility`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.mutual_visibility

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- `obligation_Sharma2018Fat_fat_fsync_0` at the reviewed model `model_fat_fsync_sharma`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Sharma2018Fat_fat_fsync_0_at_model : Prop :=
  obligation_Sharma2018Fat_fat_fsync_0 (M := model_fat_fsync_sharma) (hassumptions := model_fat_fsync_sharma_assumptions)

theorem obligation_Sharma2018Fat_fat_fsync_0_at_model_iff : obligation_Sharma2018Fat_fat_fsync_0_at_model ↔
    obligation_Sharma2018Fat_fat_fsync_0 (M := model_fat_fsync_sharma) (hassumptions := model_fat_fsync_sharma_assumptions) :=
  Iff.rfl

/-- `obligation_Alsaedi2022Fat_fat_fsync_1` at the reviewed model `model_fat_fsync_alsaedi`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Alsaedi2022Fat_fat_fsync_1_at_model : Prop :=
  obligation_Alsaedi2022Fat_fat_fsync_1 (M := model_fat_fsync_alsaedi) (hassumptions := model_fat_fsync_alsaedi_assumptions)

theorem obligation_Alsaedi2022Fat_fat_fsync_1_at_model_iff : obligation_Alsaedi2022Fat_fat_fsync_1_at_model ↔
    obligation_Alsaedi2022Fat_fat_fsync_1 (M := model_fat_fsync_alsaedi) (hassumptions := model_fat_fsync_alsaedi_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_fat_fsync_upper` at the reviewed model `model_fat_fsync_alsaedi`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_fat_fsync_upper_at_model : Prop :=
  obligation_optimal_colours_fat_fsync_upper (M := model_fat_fsync_alsaedi) (hassumptions := model_fat_fsync_alsaedi_assumptions)

theorem obligation_optimal_colours_fat_fsync_upper_at_model_iff : obligation_optimal_colours_fat_fsync_upper_at_model ↔
    obligation_optimal_colours_fat_fsync_upper (M := model_fat_fsync_alsaedi) (hassumptions := model_fat_fsync_alsaedi_assumptions) :=
  Iff.rfl

end Claims.mutual_visibility
