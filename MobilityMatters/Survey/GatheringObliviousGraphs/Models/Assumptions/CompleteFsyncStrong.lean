module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.CompleteFsyncStrong
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.CompleteFsyncStrong

@[expose] public section

/-!
# The checks of the model of the variant `complete_fsync_strong` of the family `gathering-oblivious-graphs` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The **assumptions** of the model of the variant "Complete graphs, FSYNC,
strong multiplicity detection" of the family `gathering-oblivious-graphs` are
the ones the survey records for it. -/
theorem model_complete_fsync_strong_assumptions :
    model_complete_fsync_strong.assumptions = Claims.gathering_oblivious_graphs.assumptions_complete_fsync_strong := by
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
