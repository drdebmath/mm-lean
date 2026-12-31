module

public import MobilityMatters.Survey.Evacuation.Models.DiskSearchByzantine
public import MobilityMatters.Formalization.Claims.Evacuation.DiskSearchByzantine

@[expose] public section

/-!
# The checks of the model of the variant `disk_search_byzantine` of the family `evacuation` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **assumptions** of the model of the variant "Disk search, $k$ wireless
robots, one Byzantine" of the family `evacuation` are the ones the survey
records for it. -/
theorem model_disk_search_byzantine_assumptions :
    model_disk_search_byzantine.assumptions = Claims.evacuation.assumptions_disk_search_byzantine := by
  decide

end MobilityMatters.Survey.Evacuation.Models
