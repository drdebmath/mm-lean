module

public import MobilityMatters.Survey.LeaderElectionPlane.DisorientedModel

@[expose] public section

/-!
# The rows of the variant `disoriented` of the family `leader-election-plane`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.leader_election_plane

open MobilityMatters.Formalization
open MobilityMatters.Survey.LeaderElectionPlane.DisorientedModel

/-- `obligation_lb_Dieudonne2013Geoleader_disoriented_0` at the variant's model `model_disoriented`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model : Prop :=
  obligation_lb_Dieudonne2013Geoleader_disoriented_0 (M := model_disoriented) (hassumptions := model_disoriented_assumptions)

theorem obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model_iff : obligation_lb_Dieudonne2013Geoleader_disoriented_0_at_model ↔
    obligation_lb_Dieudonne2013Geoleader_disoriented_0 (M := model_disoriented) (hassumptions := model_disoriented_assumptions) :=
  Iff.rfl

end Claims.leader_election_plane
