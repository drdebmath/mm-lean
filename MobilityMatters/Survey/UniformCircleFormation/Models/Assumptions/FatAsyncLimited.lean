module

public import MobilityMatters.Survey.UniformCircleFormation.Models.FatAsyncLimited
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.FatAsyncLimited

@[expose] public section

/-!
# The checks of the model of the variant `fat_async_limited` of the family `uniform-circle-formation` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane

/-- The **assumptions** of the model of the variant "Opaque fat robots, ASYNC,
limited visibility, compass" of the family `uniform-circle-formation` are the
ones the survey records for it. -/
theorem model_fat_async_limited_assumptions :
    model_fat_async_limited.assumptions = Claims.uniform_circle_formation.assumptions_fat_async_limited := by
  decide

end MobilityMatters.Survey.UniformCircleFormation.Models
