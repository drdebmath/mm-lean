module

public import MobilityMatters.Survey.AlignmentAmoebots.Goal
public import MobilityMatters.Formalization.Claims.AlignmentAmoebots.Stochastic

@[expose] public section

/-!
# The assumption checks of the family `AlignmentAmoebots`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.AlignmentAmoebots.Goal`
namespace MobilityMatters.Survey.AlignmentAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Schedule

/-- The assumptions this file records for the variant are the ones the survey
records, that is, the ones of the generated file `Claims.alignment_amoebots`. -/
theorem surveyAssumptions_agree :
    surveyAssumptions "stochastic" = Claims.alignment_amoebots.assumptions_stochastic := rfl

end MobilityMatters.Survey.AlignmentAmoebots
