module

public import MobilityMatters.Survey.Gathering.Models.CrashOneAxisOpaque
public import MobilityMatters.Formalization.Claims.Gathering.CrashOneAxisOpaque

@[expose] public section

/-!
# The checks of the model of the variant `crash_one_axis_opaque` of the family `gathering` against its claims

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

/-- The **assumptions** of the model of the variant "Crash faults, one common
axis, opaque robots" of the family `gathering` are the ones the survey records
for it. -/
theorem model_crash_one_axis_opaque_assumptions :
    model_crash_one_axis_opaque.assumptions = Claims.gathering.assumptions_crash_one_axis_opaque := by
  decide

end MobilityMatters.Survey.Gathering.Models
