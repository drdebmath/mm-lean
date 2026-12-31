module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.ObliviousDirection

@[expose] public section

/-!
# The rows of the variant `oblivious_direction` of the family `leader-election-amoebots`, bound to its model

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

/-- `obligation_Chalopin2026Holes_oblivious_direction_0` at the variant's model `model_oblivious_direction`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Chalopin2026Holes_oblivious_direction_0_at_model : Prop :=
  obligation_Chalopin2026Holes_oblivious_direction_0 (M := model_oblivious_direction) (hassumptions := model_oblivious_direction_assumptions)

theorem obligation_Chalopin2026Holes_oblivious_direction_0_at_model_iff : obligation_Chalopin2026Holes_oblivious_direction_0_at_model ↔
    obligation_Chalopin2026Holes_oblivious_direction_0 (M := model_oblivious_direction) (hassumptions := model_oblivious_direction_assumptions) :=
  Iff.rfl

end Claims.leader_election_amoebots
