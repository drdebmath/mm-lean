module

public import MobilityMatters.Survey.UniformDeploymentMyopic.Models.SsyncQuiescent

@[expose] public section

/-!
# The rows of the variant `ssync_quiescent` of the family `uniform-deployment-myopic`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.uniform_deployment_myopic

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformDeploymentMyopic.Models.SsyncQuiescent

/-- `obligation_Shibata2026Myopic_ssync_quiescent_0` at the variant's model `model_ssync_quiescent`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Shibata2026Myopic_ssync_quiescent_0_at_model : Prop :=
  obligation_Shibata2026Myopic_ssync_quiescent_0 (M := model_ssync_quiescent) (hassumptions := model_ssync_quiescent_assumptions_eq)

theorem obligation_Shibata2026Myopic_ssync_quiescent_0_at_model_iff : obligation_Shibata2026Myopic_ssync_quiescent_0_at_model ↔
    obligation_Shibata2026Myopic_ssync_quiescent_0 (M := model_ssync_quiescent) (hassumptions := model_ssync_quiescent_assumptions_eq) :=
  Iff.rfl

/-- `open_ssync_quiescent_uniform_deployment_myopic_1` at the variant's model `model_ssync_quiescent`: a proof counts for the row only with this statement (`accept.py`). -/
def open_ssync_quiescent_uniform_deployment_myopic_1_at_model : Prop :=
  open_ssync_quiescent_uniform_deployment_myopic_1 (M := model_ssync_quiescent) (hassumptions := model_ssync_quiescent_assumptions_eq)

theorem open_ssync_quiescent_uniform_deployment_myopic_1_at_model_iff : open_ssync_quiescent_uniform_deployment_myopic_1_at_model ↔
    open_ssync_quiescent_uniform_deployment_myopic_1 (M := model_ssync_quiescent) (hassumptions := model_ssync_quiescent_assumptions_eq) :=
  Iff.rfl

end Claims.uniform_deployment_myopic
