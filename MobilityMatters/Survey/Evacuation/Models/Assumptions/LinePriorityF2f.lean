module

public import MobilityMatters.Survey.Evacuation.Models.LinePriorityF2f
public import MobilityMatters.Formalization.Claims.Evacuation.LinePriorityF2f

@[expose] public section

/-!
# The checks of the model of the variant `line_priority_f2f` of the family `evacuation` against its claims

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

/-- The **assumptions** of the model of the variant "Line, priority
evacuation, queen and one face-to-face servant" of the family `evacuation` are
the ones the survey records for it. -/
theorem model_line_priority_f2f_assumptions :
    model_line_priority_f2f.assumptions = Claims.evacuation.assumptions_line_priority_f2f := by
  decide

end MobilityMatters.Survey.Evacuation.Models
