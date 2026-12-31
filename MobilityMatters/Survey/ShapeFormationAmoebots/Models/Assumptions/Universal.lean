module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Models.Universal
public import MobilityMatters.Formalization.Claims.ShapeFormationAmoebots.Universal

@[expose] public section

/-!
# The checks of the model of the variant `universal` of the family `shape-formation-amoebots` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **assumptions** of the model of the variant "Universal shapes,
sequential, randomized" of the family `shape-formation-amoebots` are the ones
the survey records for it. -/
theorem model_universal_assumptions :
    model_universal.assumptions = Claims.shape_formation_amoebots.assumptions_universal := by
  decide

end MobilityMatters.Survey.ShapeFormationAmoebots.Models
