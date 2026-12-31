module

public import MobilityMatters.Survey.Gathering.Models.LightsSsyncSelfstab
public import MobilityMatters.Formalization.Claims.Gathering.LightsSsyncSelfstab

@[expose] public section

/-!
# The checks of the model of the variant `lights_ssync_selfstab` of the family `gathering` against its claims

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

/-- The **assumptions** of the model of the variant "Self-stabilizing
gathering, full lights, SSYNC, strong multiplicity detection" of the family
`gathering` are the ones the survey records for it. -/
theorem model_lights_ssync_selfstab_assumptions :
    model_lights_ssync_selfstab.assumptions = Claims.gathering.assumptions_lights_ssync_selfstab := by
  decide

theorem model_lights_ssync_selfstab_program_lights_assumptions :
    model_lights_ssync_selfstab_program_lights.assumptions = Claims.gathering.assumptions_lights_ssync_selfstab := by
  decide

end MobilityMatters.Survey.Gathering.Models
