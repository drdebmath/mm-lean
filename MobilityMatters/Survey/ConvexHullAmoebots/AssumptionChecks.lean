module

public import MobilityMatters.Survey.ConvexHullAmoebots.Goal
public import MobilityMatters.Formalization.Claims.ConvexHullAmoebots.Basic

@[expose] public section

/-!
# The assumption checks of the family `ConvexHullAmoebots`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.ConvexHullAmoebots.Goal`
namespace MobilityMatters.Survey.ConvexHullAmoebots

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Matter
open MobilityMatters.Formalization

/-- The assumptions this file records for the variant are the ones the survey
records, that is, the ones of the generated file `Claims.convex_hull_amoebots`. -/
theorem surveyAssumptions_agree :
    surveyAssumptions "basic" = Claims.convex_hull_amoebots.assumptions_basic := by
  rfl

end MobilityMatters.Survey.ConvexHullAmoebots
