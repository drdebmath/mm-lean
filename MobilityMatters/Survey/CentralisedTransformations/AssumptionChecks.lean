module

public import MobilityMatters.Assemble.Matter
public import MobilityMatters.Survey.CentralisedTransformations.Goal
public import MobilityMatters.Formalization.Claims.CentralisedTransformations.Rotation
public import MobilityMatters.Formalization.Claims.CentralisedTransformations.Sliding

@[expose] public section

/-!
# The assumption checks of the family `CentralisedTransformations`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Assemble.Matter`
namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis

/-- The assumptions of the variant `sliding`, as the survey records them. -/
theorem axesToAssumptions_centralised_sliding :
    axesToAssumptions centralisedSlidingAxes centralisedGoal =
      Claims.centralised_transformations.assumptions_sliding := by
  simp [axesToAssumptions, recorded, centralisedSlidingAxes, centralisedGoal,
    MatterFamily.axes, MatterFamily.fixedAxes, Randomness.id, Connectivity.id,
    Mechanism.id, Memory.id, Movement.id, Orientation.id, Scheduler.id, Shape.id,
    Space.id, Claims.centralised_transformations.assumptions_sliding]

end MobilityMatters.Assemble.Matter

-- from `MobilityMatters.Survey.CentralisedTransformations.Goal`
namespace MobilityMatters.Survey.CentralisedTransformations

open Classical
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Formalization (Assumptions)

/-- The assumptions this file records for the two variants are the ones the survey
records, that is, the ones of the generated file `Claims.centralised_transformations`. -/
theorem variantAssumptions_agree :
    surveyAssumptions "rotation" = Claims.centralised_transformations.assumptions_rotation ∧
      surveyAssumptions "sliding" = Claims.centralised_transformations.assumptions_sliding := by
  exact ⟨rfl, rfl⟩

end MobilityMatters.Survey.CentralisedTransformations
