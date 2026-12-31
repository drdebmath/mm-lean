module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.EventDriven
public import MobilityMatters.Formalization.Claims.ScatteringAmoebots.EventDriven

@[expose] public section

/-!
# The checks of the model of the variant `event_driven` of the family `scattering-amoebots` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **assumptions** of the model of the variant "SILBOT with event-driven
activation" of the family `scattering-amoebots` are the ones the survey
records for it. -/
theorem model_event_driven_assumptions :
    model_event_driven.assumptions = Claims.scattering_amoebots.assumptions_event_driven := by
  decide

end MobilityMatters.Survey.ScatteringAmoebots.Models
