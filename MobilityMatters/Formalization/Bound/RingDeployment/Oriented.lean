module

public import MobilityMatters.Survey.RingDeployment.Models.Assumptions.Oriented

@[expose] public section

/-!
# The rows of the variant `oriented` of the family `ring-deployment`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.ring_deployment

open MobilityMatters.Formalization
open MobilityMatters.Survey.RingDeployment.Models

/-- `obligation_Flocchini2008Deployment_oriented_0` at the variant's model `model_oriented`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Flocchini2008Deployment_oriented_0_at_model : Prop :=
  obligation_Flocchini2008Deployment_oriented_0 (M := model_oriented) (hassumptions := model_oriented_assumptions)

theorem obligation_Flocchini2008Deployment_oriented_0_at_model_iff : obligation_Flocchini2008Deployment_oriented_0_at_model ↔
    obligation_Flocchini2008Deployment_oriented_0 (M := model_oriented) (hassumptions := model_oriented_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_oriented` at the variant's model `model_oriented`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_oriented_at_model : Prop :=
  obligation_optimal_colours_oriented (M := model_oriented) (hassumptions := model_oriented_assumptions)

theorem obligation_optimal_colours_oriented_at_model_iff : obligation_optimal_colours_oriented_at_model ↔
    obligation_optimal_colours_oriented (M := model_oriented) (hassumptions := model_oriented_assumptions) :=
  Iff.rfl

end Claims.ring_deployment
