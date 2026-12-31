module

public import MobilityMatters.Survey.MovingTargetSearch.Models.LineTwoF2fTowardDistance
public import MobilityMatters.Formalization.Claims.MovingTargetSearch.LineTwoF2fTowardDistance

@[expose] public section

/-!
# The checks of the model of the variant `line_two_f2f_toward_distance` of the family `moving-target-search` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.MovingTargetSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.MovingTarget

/-- The **assumptions** of the model of the variant "Line, two face-to-face
robots, toward, $d$ known" of the family `moving-target-search` are the ones
the survey records for it. -/
theorem model_line_two_f2f_toward_distance_assumptions :
    model_line_two_f2f_toward_distance.assumptions = Claims.moving_target_search.assumptions_line_two_f2f_toward_distance := by
  decide

end MobilityMatters.Survey.MovingTargetSearch.Models
