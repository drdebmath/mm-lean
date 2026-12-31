module

public import MobilityMatters.Survey.Separation.Goal
public import MobilityMatters.Formalization.Claims.Separation

@[expose] public section

/-!
# The assumption checks of the family `Separation`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.Separation.Goal`
namespace MobilityMatters.Survey.Separation

open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization
variable {n m : ℕ}

/-- The assumptions of the standard variant are the ones the generated file
records for it. -/
theorem standardAssumptions_agrees_with_claims :
    ∀ p ∈ Claims.separation.assumptions_async, p ∈ standardAssumptions := by
  simp [standardAssumptions, asyncAssumptions, Claims.separation.assumptions_async]

/-- The assumptions of the variant `async` are the ones the generated file
records for it. -/
theorem asyncAssumptions_agrees_with_claims :
    ∀ p ∈ Claims.separation.assumptions_async, p ∈ asyncAssumptions := by
  simp [asyncAssumptions, Claims.separation.assumptions_async]

/-- The assumptions of the variant `opaque` are the ones the generated file
records for it. -/
theorem opaqueAssumptions_agrees_with_claims :
    ∀ p ∈ Claims.separation.assumptions_v_opaque, p ∈ opaqueAssumptions := by
  simp [opaqueAssumptions, Claims.separation.assumptions_v_opaque]

end MobilityMatters.Survey.Separation
