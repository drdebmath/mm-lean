module

public import MobilityMatters.Survey.Scattering.Goal
public import MobilityMatters.Formalization.Claims.Scattering.Async
public import MobilityMatters.Formalization.Claims.Scattering.Limited
public import MobilityMatters.Formalization.Claims.Scattering.SsyncRandomized
public import MobilityMatters.Formalization.Claims.Scattering.WeakMultiplicity

@[expose] public section

/-!
# The assumption checks of the family `Scattering`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.Scattering.Goal`
namespace MobilityMatters.Survey.Scattering

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Schedule
variable {n : ℕ}

/-- The assumptions this file records for the four variants are the ones the survey
records, that is, the ones of the generated file `Claims.scattering`. -/
theorem surveyAssumptions_agree :
    surveyAssumptions "ssync-randomized" = Claims.scattering.assumptions_ssync_randomized ∧
      surveyAssumptions "weak-multiplicity" =
        Claims.scattering.assumptions_weak_multiplicity ∧
      surveyAssumptions "async" = Claims.scattering.assumptions_async ∧
      surveyAssumptions "limited" = Claims.scattering.assumptions_limited := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end MobilityMatters.Survey.Scattering
