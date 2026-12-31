module

public import MobilityMatters.Survey.SeparationAmoebots.Goal
public import MobilityMatters.Formalization.Claims.SeparationAmoebots.Stochastic

@[expose] public section

/-!
# The assumption checks of the family `SeparationAmoebots`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.SeparationAmoebots.Goal`
namespace MobilityMatters.Survey.SeparationAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Schedule
open MobilityMatters.Specs

/-- The assumptions this file records for the variant are the ones the survey
records, that is, the ones of the generated file `Claims.separation_amoebots`. -/
theorem surveyAssumptions_agree :
    surveyAssumptions "stochastic" = Claims.separation_amoebots.assumptions_stochastic := rfl

end MobilityMatters.Survey.SeparationAmoebots
