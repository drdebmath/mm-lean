module

public import MobilityMatters.Survey.Gathering.Models.DefectedFsyncNonRigid
public import MobilityMatters.Formalization.Claims.Gathering.DefectedFsyncNonRigid

@[expose] public section

/-!
# The checks of the model of the variant `defected_fsync_non_rigid` of the family `gathering`
against its claims

GENERATED FILE, by `scripts/generate_models.py` (hub task 818)
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization

/-- The **assumptions** of the model of the variant `defected_fsync_non_rigid` are the ones the
survey records. -/
theorem model_defected_fsync_non_rigid_assumptions :
    model_defected_fsync_non_rigid.assumptions =
      Claims.gathering.assumptions_defected_fsync_non_rigid := rfl

end MobilityMatters.Survey.Gathering.Models
