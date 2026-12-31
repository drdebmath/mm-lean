module

public import MobilityMatters.Survey.GatheringGraphs.Models.Homonymous
public import MobilityMatters.Formalization.Claims.GatheringGraphs.Homonymous

@[expose] public section

/-!
# The checks of the model of the variant `homonymous` of the family `gathering-graphs` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **assumptions** of the model of the variant "Homonymous agents" of the
family `gathering-graphs` are the ones the survey records for it. -/
theorem model_homonymous_assumptions :
    model_homonymous.assumptions = Claims.gathering_graphs.assumptions_homonymous := by
  decide

end MobilityMatters.Survey.GatheringGraphs.Models
