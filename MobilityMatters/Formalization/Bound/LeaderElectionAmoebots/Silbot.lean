module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.Silbot

@[expose] public section

/-!
# The rows of the variant `silbot` of the family `leader-election-amoebots`, bound to its model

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

/-- `obligation_DAngelo2020Silent_silbot_0` at the variant's model `model_silbot`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DAngelo2020Silent_silbot_0_at_model : Prop :=
  obligation_DAngelo2020Silent_silbot_0 (M := model_silbot) (hassumptions := model_silbot_assumptions)

theorem obligation_DAngelo2020Silent_silbot_0_at_model_iff : obligation_DAngelo2020Silent_silbot_0_at_model ↔
    obligation_DAngelo2020Silent_silbot_0 (M := model_silbot) (hassumptions := model_silbot_assumptions) :=
  Iff.rfl

end Claims.leader_election_amoebots
