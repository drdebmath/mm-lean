module

public import MobilityMatters.Survey.ConsensusAmoebots.Circuits

@[expose] public section

/-!
# The rows of the variant `circuits` of the family `consensus-amoebots`, bound to its model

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
open MobilityMatters.Survey.ConsensusAmoebots.Circuits

/-- `obligation_Feldmann2022Coordinating_circuits_0` at the variant's model `model_circuits`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Feldmann2022Coordinating_circuits_0_at_model : Prop :=
  obligation_Feldmann2022Coordinating_circuits_0 (M := model_circuits) (hassumptions := model_circuits_assumptions)

theorem obligation_Feldmann2022Coordinating_circuits_0_at_model_iff : obligation_Feldmann2022Coordinating_circuits_0_at_model ↔
    obligation_Feldmann2022Coordinating_circuits_0 (M := model_circuits) (hassumptions := model_circuits_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_circuits_upper` at the variant's model `model_circuits`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_circuits_upper_at_model : Prop :=
  obligation_optimal_time_circuits_upper (M := model_circuits) (hassumptions := model_circuits_assumptions)

theorem obligation_optimal_time_circuits_upper_at_model_iff : obligation_optimal_time_circuits_upper_at_model ↔
    obligation_optimal_time_circuits_upper (M := model_circuits) (hassumptions := model_circuits_assumptions) :=
  Iff.rfl

end Claims.consensus_amoebots
