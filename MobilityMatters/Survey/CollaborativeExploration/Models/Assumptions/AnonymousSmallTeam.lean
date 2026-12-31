module

public import MobilityMatters.Survey.CollaborativeExploration.Models.AnonymousSmallTeam
public import MobilityMatters.Formalization.Claims.CollaborativeExploration.AnonymousSmallTeam

@[expose] public section

/-!
# The checks of the model of the variant `anonymous_small_team` of the family `collaborative-exploration` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **assumptions** of the model of the variant "Anonymous graphs, a team
of constant-memory agents" of the family `collaborative-exploration` are the
ones the survey records for it. -/
theorem model_anonymous_small_team_assumptions :
    model_anonymous_small_team.assumptions = Claims.collaborative_exploration.assumptions_anonymous_small_team := by
  decide

end MobilityMatters.Survey.CollaborativeExploration.Models
