module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.StationaryDirection
public import MobilityMatters.Assemble.Matter.StationaryDirectionRuntime

@[expose] public section

/-!
# The rows of the variant `stationary_direction` of the family `leader-election-amoebots`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.leader_election_amoebots

open MobilityMatters.Formalization
open MobilityMatters.Survey.LeaderElectionAmoebots.Models

/-- `obligation_lb_Chalopin2026Stationary_stationary_direction_0` at the reviewed model `model_stationary_direction_explicit_sync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Chalopin2026Stationary_stationary_direction_0_at_model : Prop :=
  obligation_lb_Chalopin2026Stationary_stationary_direction_0 (M := model_stationary_direction_explicit_sync) (hassumptions := model_stationary_direction_explicit_sync_assumptions)

theorem obligation_lb_Chalopin2026Stationary_stationary_direction_0_at_model_iff : obligation_lb_Chalopin2026Stationary_stationary_direction_0_at_model ↔
    obligation_lb_Chalopin2026Stationary_stationary_direction_0 (M := model_stationary_direction_explicit_sync) (hassumptions := model_stationary_direction_explicit_sync_assumptions) :=
  Iff.rfl

end Claims.leader_election_amoebots
