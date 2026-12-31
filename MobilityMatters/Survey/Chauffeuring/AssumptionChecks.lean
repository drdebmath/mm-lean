module

public import MobilityMatters.Survey.Chauffeuring.Goal
public import MobilityMatters.Formalization.Claims.Chauffeuring.Any
public import MobilityMatters.Formalization.Claims.Chauffeuring.One
public import MobilityMatters.Formalization.Claims.Chauffeuring.Two

@[expose] public section

/-!
# The assumption checks of the family `Chauffeuring`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.Chauffeuring.Goal`
namespace MobilityMatters.Survey.Chauffeuring

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Search
open MobilityMatters.Specs
variable {A : Strategy}

/-- The defaults agree with the assumptions the survey records for the standard
variant `any`, and the other two variants record the number of exits. -/
theorem defaultAssumptions_agrees :
    ("speeds", "distinct") ∈ Claims.chauffeuring.assumptions_any ∧
      ("exits", "one") ∈ Claims.chauffeuring.assumptions_one ∧
      ("exits", "two") ∈ Claims.chauffeuring.assumptions_two := by
  simp [Claims.chauffeuring.assumptions_any, Claims.chauffeuring.assumptions_one,
    Claims.chauffeuring.assumptions_two]

end MobilityMatters.Survey.Chauffeuring
