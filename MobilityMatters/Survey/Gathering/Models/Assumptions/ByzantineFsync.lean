module

public import MobilityMatters.Survey.Gathering.Models.ByzantineFsync
public import MobilityMatters.Formalization.Claims.Gathering.ByzantineFsync

@[expose] public section

/-!
# The checks of the model of the variant `byzantine_fsync` of the family `gathering` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **assumptions** of the model of the variant "Byzantine faults, FSYNC"
of the family `gathering` are the ones the survey records for it. -/
theorem model_byzantine_fsync_assumptions :
    model_byzantine_fsync.assumptions = Claims.gathering.assumptions_byzantine_fsync := by
  decide

/-- Changing the explicit fault budget does not change the survey assumptions. -/
theorem model_byzantine_fsync_with_budget_assumptions (f : ℕ) :
    (model_byzantine_fsync_with_budget f).assumptions =
      Claims.gathering.assumptions_byzantine_fsync := by
  exact model_byzantine_fsync_assumptions

end MobilityMatters.Survey.Gathering.Models
