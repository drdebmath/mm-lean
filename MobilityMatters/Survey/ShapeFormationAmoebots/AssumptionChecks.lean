module

public import MobilityMatters.Assemble.Matter
public import MobilityMatters.Survey.ShapeFormationAmoebots.Goal
public import MobilityMatters.Formalization.Claims.ShapeFormationAmoebots.Deterministic
public import MobilityMatters.Formalization.Claims.ShapeFormationAmoebots.SilbotChirality
public import MobilityMatters.Formalization.Claims.ShapeFormationAmoebots.SilbotLine
public import MobilityMatters.Formalization.Claims.ShapeFormationAmoebots.Universal

@[expose] public section

/-!
# The assumption checks of the family `ShapeFormationAmoebots`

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

/-- The assumptions of the variant `universal`, as the survey records them. -/
theorem axesToAssumptions_shape_formation_universal :
    axesToAssumptions shapeFormationUniversalAxes shapeFormationGoal =
      Claims.shape_formation_amoebots.assumptions_universal := by
  simp [axesToAssumptions, recorded, shapeFormationUniversalAxes, shapeFormationGoal,
    MatterFamily.axes, MatterFamily.fixedAxes, Randomness.id, Connectivity.id,
    Mechanism.id, Memory.id, Movement.id, Orientation.id, Scheduler.id, Shape.id,
    Space.id, Claims.shape_formation_amoebots.assumptions_universal]

end MobilityMatters.Assemble.Matter

-- from `MobilityMatters.Survey.ShapeFormationAmoebots.Goal`
namespace MobilityMatters.Survey.ShapeFormationAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Specs
variable {n : ℕ}

/-- The assumptions this file records for the four variants are the ones the
survey records, that is, the ones of the generated file
`Claims.shape_formation_amoebots`. -/
theorem surveyAssumptions_agree :
    surveyAssumptions "deterministic" =
        Claims.shape_formation_amoebots.assumptions_deterministic ∧
      surveyAssumptions "universal" = Claims.shape_formation_amoebots.assumptions_universal ∧
      surveyAssumptions "silbot-chirality" =
        Claims.shape_formation_amoebots.assumptions_silbot_chirality ∧
      surveyAssumptions "silbot-line" = Claims.shape_formation_amoebots.assumptions_silbot_line := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end MobilityMatters.Survey.ShapeFormationAmoebots
