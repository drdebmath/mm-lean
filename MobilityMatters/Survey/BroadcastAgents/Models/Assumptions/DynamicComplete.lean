module

public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicComplete
public import MobilityMatters.Formalization.Claims.BroadcastAgents.DynamicComplete

@[expose] public section

/-!
# The checks of the model of the variant `dynamic_complete` of the family `broadcast-agents` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.BroadcastAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents

/-- The **assumptions** of the model of the variant "Dynamic complete graphs"
of the family `broadcast-agents` are the ones the survey records for it. -/
theorem model_dynamic_complete_assumptions :
    model_dynamic_complete.assumptions = Claims.broadcast_agents.assumptions_dynamic_complete := by
  decide

end MobilityMatters.Survey.BroadcastAgents.Models
