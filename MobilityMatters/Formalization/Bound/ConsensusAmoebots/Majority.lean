module

public import MobilityMatters.Survey.ConsensusAmoebots.ConsensusModel

@[expose] public section

/-!
# The rows of the variant `majority` of the family `consensus-amoebots`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.consensus_amoebots

open MobilityMatters.Formalization
open MobilityMatters.Survey.ConsensusAmoebots

/-- `obligation_DiLuna2026Consensus_majority_0` at the variant's model `model_majority`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DiLuna2026Consensus_majority_0_at_model : Prop :=
  obligation_DiLuna2026Consensus_majority_0 (M := model_majority) (hassumptions := model_majority_assumptions)
    (longest := MobilityMatters.Survey.ConsensusAmoebots.longest)

theorem obligation_DiLuna2026Consensus_majority_0_at_model_iff : obligation_DiLuna2026Consensus_majority_0_at_model ↔
    obligation_DiLuna2026Consensus_majority_0 (M := model_majority) (hassumptions := model_majority_assumptions)
    (longest := MobilityMatters.Survey.ConsensusAmoebots.longest) :=
  Iff.rfl

end Claims.consensus_amoebots
