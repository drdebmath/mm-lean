module

public import MobilityMatters.Survey.UniformCircleFormation.Goal
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.Async
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.FatAsyncLimited
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.FatSsync
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.OpaqueLights
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.OpaqueLightsFsync
public import MobilityMatters.Formalization.Claims.UniformCircleFormation.Ssync

@[expose] public section

/-!
# The claims-reading checks of `Goal.lean`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/UniformCircleFormation/Goal.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `Goal.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation

open Classical
open MobilityMatters.Common (System Algorithm Execution)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization
variable {n : ℕ}

/-- The assumption lists of the six variants of the family, as the survey records
them in `data/problems/uniform-circle-formation.json`. -/
def variantAssumptions : List Formalization.Assumptions :=
  [Claims.uniform_circle_formation.assumptions_async,
    Claims.uniform_circle_formation.assumptions_ssync,
    Claims.uniform_circle_formation.assumptions_opaque_lights,
    Claims.uniform_circle_formation.assumptions_opaque_lights_fsync,
    Claims.uniform_circle_formation.assumptions_fat_ssync,
    Claims.uniform_circle_formation.assumptions_fat_async_limited]

/-- The defaults agree with the assumptions the survey records for the standard
variant `async`. -/
theorem defaultAssumptions_agrees :
    ("body", "point") ∈ Claims.uniform_circle_formation.assumptions_async ∧
      ("visibility", "unlimited") ∈ Claims.uniform_circle_formation.assumptions_async ∧
      ("opacity", "transparent") ∈ Claims.uniform_circle_formation.assumptions_async ∧
      ("faults", "none") ∈ Claims.uniform_circle_formation.assumptions_async := by
  simp [Claims.uniform_circle_formation.assumptions_async]

/-- The family has six variants. -/
theorem variantAssumptions_length : variantAssumptions.length = 6 := by
  simp [variantAssumptions]

end MobilityMatters.Survey.UniformCircleFormation
