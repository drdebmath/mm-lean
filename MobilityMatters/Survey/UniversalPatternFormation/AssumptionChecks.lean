module

public import MobilityMatters.Survey.UniversalPatternFormation.Goal
public import MobilityMatters.Formalization.Claims.UniversalPatternFormation

@[expose] public section

/-!
# The assumption checks of the family `UniversalPatternFormation`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.UniversalPatternFormation.Goal`
namespace MobilityMatters.Survey.UniversalPatternFormation

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Goals (FirstTime EventuallyForever constRun)
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Survey
variable {n : ℕ}

/-- The defaults agree with the assumptions the survey records for the standard
variant `sequential`. -/
theorem defaultAssumptions_agrees :
    ("body", "point") ∈ Claims.universal_pattern_formation.assumptions_sequential ∧
      ("visibility", "unlimited") ∈ Claims.universal_pattern_formation.assumptions_sequential ∧
      ("opacity", "transparent") ∈ Claims.universal_pattern_formation.assumptions_sequential ∧
      ("faults", "none") ∈ Claims.universal_pattern_formation.assumptions_sequential ∧
      ("scheduler", "sequential") ∈ Claims.universal_pattern_formation.assumptions_sequential := by
  simp [Claims.universal_pattern_formation.assumptions_sequential]

end MobilityMatters.Survey.UniversalPatternFormation
