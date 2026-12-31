module

public import MobilityMatters.Assemble.Matter
public import MobilityMatters.Survey.ScatteringAmoebots.Goal
public import MobilityMatters.Formalization.Claims.ScatteringAmoebots.Silbot

@[expose] public section

/-!
# The assumption checks of the family `ScatteringAmoebots`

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

/-- The assumptions of the variant `silbot`, as the survey records them. -/
theorem axesToAssumptions_scattering_silbot :
    axesToAssumptions scatteringSilbotAxes scatteringGoal =
      Claims.scattering_amoebots.assumptions_silbot := by
  simp [axesToAssumptions, recorded, scatteringSilbotAxes, scatteringGoal,
    MatterFamily.axes, MatterFamily.fixedAxes, Randomness.id, Connectivity.id,
    Mechanism.id, Memory.id, Movement.id, Orientation.id, Scheduler.id, Shape.id,
    Space.id, Claims.scattering_amoebots.assumptions_silbot]

end MobilityMatters.Assemble.Matter

-- from `MobilityMatters.Survey.ScatteringAmoebots.Goal`
namespace MobilityMatters.Survey.ScatteringAmoebots

open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Specs
open MobilityMatters.Formalization

/-- The assumptions this file records for the variant `silbot` are the ones the
survey records, that is, the ones of the generated file
`Claims.scattering_amoebots`. -/
theorem surveyAssumptions_agree :
    surveyAssumptions "silbot" = Claims.scattering_amoebots.assumptions_silbot := rfl

end MobilityMatters.Survey.ScatteringAmoebots
