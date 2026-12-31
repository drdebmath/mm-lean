module

public import MobilityMatters.Survey.EnergyDelivery.Models.PathUniform
public import MobilityMatters.Formalization.Claims.EnergyDelivery.PathUniform

@[expose] public section

/-!
# The checks of the model of the variant `path_uniform` of the family `energy-delivery` against its claims

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.

The declarations of the variant that read its claims (the theorem `model_<variant>_assumptions`
and the like) were moved here on 13 Nov 2026, verbatim, so that the model file imports no
claims: a proof that states a row imports this file (or the claims file), a proof that uses
only the model's definitions imports the model file alone.
-/

namespace MobilityMatters.Survey.EnergyDelivery.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.EnergyDelivery

/-- The **assumptions** of the model of the variant "Paths, equal budgets" of
the family `energy-delivery` are the ones the survey records for it. -/
theorem model_path_uniform_assumptions :
    model_path_uniform.assumptions = Claims.energy_delivery.assumptions_path_uniform := by
  decide

end MobilityMatters.Survey.EnergyDelivery.Models
