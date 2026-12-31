module

public import MobilityMatters.Survey.CentralisedTransformations.Models.Sliding
public import MobilityMatters.Formalization.Claims.CentralisedTransformations.Sliding

@[expose] public section

/-!
# The checks of the model of the variant `sliding` of the family `centralised-transformations` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-- The **assumptions** of the model of the variant "Rotation and sliding" of
the family `centralised-transformations` are the ones the survey records for
it. -/
theorem model_sliding_assumptions :
    model_sliding.assumptions = Claims.centralised_transformations.assumptions_sliding := by
  decide

/-- The **assumptions** of the parallel model are the variant's, with the
measure `time` read as parallel time. -/
theorem model_sliding_parallel_assumptions :
    model_sliding_parallel.assumptions = Claims.centralised_transformations.assumptions_sliding_parallel := by
  decide

end MobilityMatters.Survey.CentralisedTransformations.Models
