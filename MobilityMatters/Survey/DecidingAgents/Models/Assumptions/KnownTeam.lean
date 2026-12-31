module

public import MobilityMatters.Survey.DecidingAgents.Models.KnownTeam
public import MobilityMatters.Formalization.Claims.DecidingAgents.KnownTeam

@[expose] public section

/-!
# The checks of the model of the variant `known_team` of the family `deciding-agents` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.DecidingAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents

/-- The **assumptions** of the model of the variant "Two or more agents that
know their number" of the family `deciding-agents` are the ones the survey
records for it. -/
theorem model_known_team_assumptions :
    model_known_team.assumptions = Claims.deciding_agents.assumptions_known_team := by
  decide

end MobilityMatters.Survey.DecidingAgents.Models
