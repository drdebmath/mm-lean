module

public import MobilityMatters.Survey.Gathering.Models.DefectedDistanceSsync
public import MobilityMatters.Formalization.Claims.Gathering.DefectedDistanceSsync

@[expose] public section

/-!
# The checks of the model of the variant `defected_distance_ssync` of the family `gathering`
against its claims

GENERATED FILE, by `scripts/generate_models.py` (hub task 816)
-/

namespace MobilityMatters.Survey.Gathering.Models

open MobilityMatters.Formalization

/-- The **assumptions** of the model of the variant `defected_distance_ssync` are the ones the
survey records. -/
theorem model_defected_distance_ssync_assumptions :
    model_defected_distance_ssync.assumptions =
      Claims.gathering.assumptions_defected_distance_ssync := rfl

end MobilityMatters.Survey.Gathering.Models
