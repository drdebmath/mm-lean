module

public import MobilityMatters.Survey.Convergence.Goal
public import MobilityMatters.Formalization.Claims.Convergence

@[expose] public section

/-!
# The assumption checks of the family `Convergence`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.Convergence.Goal`
namespace MobilityMatters.Survey.Convergence

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
variable {n : ℕ}

/-- The defaults agree with the assumptions the survey records for the standard
variant `async`. -/
theorem defaultAssumptions_agrees :
    ("body", "point") ∈ Claims.convergence.assumptions_async ∧
      ("visibility", "unlimited") ∈ Claims.convergence.assumptions_async ∧
      ("opacity", "transparent") ∈ Claims.convergence.assumptions_async ∧
      ("faults", "none") ∈ Claims.convergence.assumptions_async := by
  simp [Claims.convergence.assumptions_async]

/-- The assumptions the survey records for the other two variants of the family:
`limited-ssync` fixes the scheduler and the movement, and `limited-async` fixes
neither. -/
theorem variantAssumptions_agree :
    (("scheduler", "ssync") ∈ Claims.convergence.assumptions_limited_ssync ∧
      ("movement", "rigid") ∈ Claims.convergence.assumptions_limited_ssync) ∧
    (("body", "point") ∈ Claims.convergence.assumptions_limited_async ∧
      ("opacity", "transparent") ∈ Claims.convergence.assumptions_limited_async) := by
  simp [Claims.convergence.assumptions_limited_ssync,
    Claims.convergence.assumptions_limited_async]

end MobilityMatters.Survey.Convergence
