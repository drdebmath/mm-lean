module

public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.DynamicRingExact
public import MobilityMatters.Formalization.Claims.UniformDeploymentGraphs.DynamicRingExact

@[expose] public section

/-!
# The checks of the model of the variant `dynamic_ring_exact` of the family `uniform-deployment-graphs` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment

/-- The **assumptions** of the model of the variant "Dynamic rings, all
agents" of the family `uniform-deployment-graphs` are the ones the survey
records for it. -/
theorem model_dynamic_ring_exact_assumptions :
    model_dynamic_ring_exact.assumptions = Claims.uniform_deployment_graphs.assumptions_dynamic_ring_exact := by
  decide

end MobilityMatters.Survey.UniformDeploymentGraphs.Models
