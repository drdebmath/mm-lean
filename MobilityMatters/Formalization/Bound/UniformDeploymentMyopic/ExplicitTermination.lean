module

public import MobilityMatters.Survey.UniformDeploymentMyopic.Models.ExplicitTermination

@[expose] public section

/-!
# The rows of the variant `explicit_termination` of the family `uniform-deployment-myopic`, bound to its model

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
open MobilityMatters.Survey.UniformDeploymentMyopic.Models.ExplicitTermination

/-- `obligation_lb_Shibata2026Myopic_explicit_termination_0` at the variant's model `model_explicit_termination`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Shibata2026Myopic_explicit_termination_0_at_model : Prop :=
  obligation_lb_Shibata2026Myopic_explicit_termination_0 (M := model_explicit_termination) (hassumptions := model_explicit_termination_assumptions_eq)

theorem obligation_lb_Shibata2026Myopic_explicit_termination_0_at_model_iff : obligation_lb_Shibata2026Myopic_explicit_termination_0_at_model ↔
    obligation_lb_Shibata2026Myopic_explicit_termination_0 (M := model_explicit_termination) (hassumptions := model_explicit_termination_assumptions_eq) :=
  Iff.rfl

/-- `obligation_optimal_colours_explicit_termination` at the variant's model `model_explicit_termination`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_explicit_termination_at_model : Prop :=
  obligation_optimal_colours_explicit_termination (M := model_explicit_termination) (hassumptions := model_explicit_termination_assumptions_eq)

theorem obligation_optimal_colours_explicit_termination_at_model_iff : obligation_optimal_colours_explicit_termination_at_model ↔
    obligation_optimal_colours_explicit_termination (M := model_explicit_termination) (hassumptions := model_explicit_termination_assumptions_eq) :=
  Iff.rfl

/-- `obligation_optimal_visibility_explicit_termination` at the variant's model `model_explicit_termination`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_visibility_explicit_termination_at_model : Prop :=
  obligation_optimal_visibility_explicit_termination (M := model_explicit_termination) (hassumptions := model_explicit_termination_assumptions_eq)

theorem obligation_optimal_visibility_explicit_termination_at_model_iff : obligation_optimal_visibility_explicit_termination_at_model ↔
    obligation_optimal_visibility_explicit_termination (M := model_explicit_termination) (hassumptions := model_explicit_termination_assumptions_eq) :=
  Iff.rfl

end Claims.uniform_deployment_myopic
