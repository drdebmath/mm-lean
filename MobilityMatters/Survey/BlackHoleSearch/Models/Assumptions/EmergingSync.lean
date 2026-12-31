module

public import MobilityMatters.Survey.BlackHoleSearch.Models.EmergingSync
public import MobilityMatters.Formalization.Claims.BlackHoleSearch.EmergingSync

@[expose] public section

/-!
# The checks of the model of the variant `emerging_sync` of the family `black-hole-search` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole

/-- The **assumptions** of the model of the variant "Eventually emerging black
hole, synchronous agents, arbitrary graphs" of the family `black-hole-search`
are the ones the survey records for it. -/
theorem model_emerging_sync_assumptions :
    model_emerging_sync.assumptions = Claims.black_hole_search.assumptions_emerging_sync := by
  decide

end MobilityMatters.Survey.BlackHoleSearch.Models
