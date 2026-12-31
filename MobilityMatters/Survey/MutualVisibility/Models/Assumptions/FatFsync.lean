module

public import MobilityMatters.Survey.MutualVisibility.Models.FatFsync
public import MobilityMatters.Formalization.Claims.MutualVisibility.FatFsync

@[expose] public section

/-!
# The checks of the model of the variant `fat_fsync` of the family `mutual-visibility` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **assumptions** of the model of the variant "Fat robots, FSYNC, rigid"
of the family `mutual-visibility` are the ones the survey records for it. -/
theorem model_fat_fsync_assumptions :
    model_fat_fsync.assumptions = Claims.mutual_visibility.assumptions_fat_fsync := by
  decide

theorem model_fat_fsync_sharma_assumptions :
    model_fat_fsync_sharma.assumptions = Claims.mutual_visibility.assumptions_fat_fsync :=
  model_fat_fsync_assumptions

theorem model_fat_fsync_alsaedi_assumptions :
    model_fat_fsync_alsaedi.assumptions = Claims.mutual_visibility.assumptions_fat_fsync :=
  model_fat_fsync_assumptions

end MobilityMatters.Survey.MutualVisibility.Models
