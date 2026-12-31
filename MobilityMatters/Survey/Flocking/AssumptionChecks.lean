module

public import MobilityMatters.Survey.Flocking.Goal
public import MobilityMatters.Formalization.Claims.Flocking

@[expose] public section

/-!
# The assumption checks of the family `Flocking`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.Flocking.Goal`
namespace MobilityMatters.Survey.Flocking

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization
open Classical
variable {n : ℕ}

/-- The assumptions of the variant `basic` are the ones the generated file
records for it, together with the level-0 value of every other axis. -/
theorem basicAssumptions_agrees_with_claims :
    ∀ p ∈ basicAssumptions,
      p ∈ Claims.flocking.assumptions_basic ∨ p ∈ planeDefaults := by
  simp [basicAssumptions, planeDefaults, Claims.flocking.assumptions_basic]

/-- The assumptions of the standard variant are the ones the generated file
records for it. -/
theorem defaultAssumptions_agrees_with_claims :
    ∀ p ∈ Claims.flocking.assumptions_basic, p ∈ defaultAssumptions := by
  simp [defaultAssumptions, basicAssumptions, Claims.flocking.assumptions_basic]

end MobilityMatters.Survey.Flocking
