module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.StationaryChirality
public import MobilityMatters.Formalization.Claims.LeaderElectionAmoebots.StationaryChirality

@[expose] public section

/-!
# The checks of the model of the variant `stationary_chirality` of the family `leader-election-amoebots` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

theorem model_stationary_chirality_bazzi_assumptions :
    model_stationary_chirality_bazzi.assumptions = Claims.leader_election_amoebots.assumptions_stationary_chirality := by
  decide

theorem model_stationary_chirality_bazzi_fewer_assumptions :
    model_stationary_chirality_bazzi_fewer.assumptions = Claims.leader_election_amoebots.assumptions_stationary_chirality := by
  decide

/-- The **assumptions** of the model of the variant "Stationary, chirality,
weak scheduler" of the family `leader-election-amoebots` are the ones the
survey records for it. -/
theorem model_stationary_chirality_assumptions :
    model_stationary_chirality.assumptions = Claims.leader_election_amoebots.assumptions_stationary_chirality := by
  decide

end MobilityMatters.Survey.LeaderElectionAmoebots.Models
