module

public import MobilityMatters.Survey.Gathering.Models.FcomSequential
public import MobilityMatters.Formalization.Claims.Gathering.FcomSequential

@[expose] public section

/-!
# The checks of the model of the variant `fcom_sequential` of the family `gathering` against its claims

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

/-- The **assumptions** of the model of the variant "Gathering, external
light, sequential scheduler" of the family `gathering` are the ones the survey
records for it. -/
theorem model_fcom_sequential_assumptions :
    model_fcom_sequential.assumptions = Claims.gathering.assumptions_fcom_sequential := by
  decide

theorem model_fcom_sequential_program_lights_assumptions :
    model_fcom_sequential_program_lights.assumptions = Claims.gathering.assumptions_fcom_sequential := by
  decide

end MobilityMatters.Survey.Gathering.Models
