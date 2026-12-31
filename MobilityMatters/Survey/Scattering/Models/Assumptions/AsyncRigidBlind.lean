module

public import MobilityMatters.Survey.Scattering.Models.AsyncRigidBlind
public import MobilityMatters.Formalization.Claims.Scattering.AsyncRigidBlind

@[expose] public section

/-!
# The checks of the model of the variant `async_rigid_blind` of the family `scattering` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.Scattering.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **assumptions** of the model of the variant "Randomized, ASYNC, rigid,
weak multiplicity detection, no vision needed" of the family `scattering` are
the ones the survey records for it. -/
theorem model_async_rigid_blind_assumptions :
    model_async_rigid_blind.assumptions = Claims.scattering.assumptions_async_rigid_blind := by
  decide

end MobilityMatters.Survey.Scattering.Models
