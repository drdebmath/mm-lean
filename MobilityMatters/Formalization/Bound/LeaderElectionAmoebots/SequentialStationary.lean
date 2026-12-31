module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Assumptions.SequentialStationary

@[expose] public section

/-!
# The rows of the variant `sequential_stationary` of the family `leader-election-amoebots`, bound to its model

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

/-- `obligation_Briones2023Asynchronous_sequential_stationary_0` at the reviewed model `model_sequential_stationary_briones`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Briones2023Asynchronous_sequential_stationary_0_at_model : Prop :=
  obligation_Briones2023Asynchronous_sequential_stationary_0 (M := model_sequential_stationary_briones) (hassumptions := model_sequential_stationary_briones_assumptions)

theorem obligation_Briones2023Asynchronous_sequential_stationary_0_at_model_iff : obligation_Briones2023Asynchronous_sequential_stationary_0_at_model ↔
    obligation_Briones2023Asynchronous_sequential_stationary_0 (M := model_sequential_stationary_briones) (hassumptions := model_sequential_stationary_briones_assumptions) :=
  Iff.rfl

end Claims.leader_election_amoebots
