module

public import MobilityMatters.Survey.Exploration.Models.Stop
public import MobilityMatters.Formalization.Claims.Exploration.Stop

@[expose] public section

/-!
# The checks of the model of the variant `stop` of the family `exploration` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **assumptions** of the model of the variant "Exploration with stop,
nothing known" of the family `exploration` are the ones the survey records for
it. -/
theorem model_stop_assumptions :
    model_stop.assumptions = Claims.exploration.assumptions_stop := by
  decide

end MobilityMatters.Survey.Exploration.Models
