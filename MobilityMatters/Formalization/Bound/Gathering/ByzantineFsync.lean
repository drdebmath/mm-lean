module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.ByzantineFsync

@[expose] public section

/-!
# The rows of the variant `byzantine_fsync` of the family `gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- `obligation_Agmon2006Fault_byzantine_fsync_0` at the variant's model `model_byzantine_fsync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Agmon2006Fault_byzantine_fsync_0_at_model : Prop :=
  obligation_Agmon2006Fault_byzantine_fsync_0 (M := model_byzantine_fsync) (hassumptions := model_byzantine_fsync_assumptions)

theorem obligation_Agmon2006Fault_byzantine_fsync_0_at_model_iff : obligation_Agmon2006Fault_byzantine_fsync_0_at_model ↔
    obligation_Agmon2006Fault_byzantine_fsync_0 (M := model_byzantine_fsync) (hassumptions := model_byzantine_fsync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_byzantine_fsync` at the variant's model `model_byzantine_fsync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_byzantine_fsync_at_model : Prop :=
  obligation_optimal_colours_byzantine_fsync (M := model_byzantine_fsync) (hassumptions := model_byzantine_fsync_assumptions)

theorem obligation_optimal_colours_byzantine_fsync_at_model_iff : obligation_optimal_colours_byzantine_fsync_at_model ↔
    obligation_optimal_colours_byzantine_fsync (M := model_byzantine_fsync) (hassumptions := model_byzantine_fsync_assumptions) :=
  Iff.rfl

end Claims.gathering
