module

public import MobilityMatters.Survey.Dispersion.Models.CrashGridOriented
public import MobilityMatters.Formalization.Claims.Dispersion.CrashGridOriented

@[expose] public section

/-!
# The checks of the model of the variant `crash_grid_oriented` of the family `dispersion` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **assumptions** of the model of the variant "Crash faults on oriented
grids" of the family `dispersion` are the ones the survey records for it. -/
theorem model_crash_grid_oriented_assumptions :
    model_crash_grid_oriented.assumptions = Claims.dispersion.assumptions_crash_grid_oriented := by
  decide

end MobilityMatters.Survey.Dispersion.Models
