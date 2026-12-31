module

public import MobilityMatters.Survey.Decontamination.Goal
public import MobilityMatters.Formalization.Claims.Decontamination.Trees
public import MobilityMatters.Formalization.Claims.Decontamination.UnknownMonotone

@[expose] public section

/-!
# The assumption checks of the family `Decontamination`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.Decontamination.Goal`
namespace MobilityMatters.Survey.Decontamination

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Specs
variable {V : Type*} {k : ℕ}

/-- The standard setting is the one the survey records for the variant `trees`. -/
theorem standardAssumptions_eq :
    standardAssumptions = Claims.decontamination.assumptions_trees := rfl

/-- The variant `unknown-monotone` leaves the `knowledge` and the `topology` axes out:
they take their default values, "unknown" and "arbitrary", and the `timing` axis takes
its default value, "async". -/
theorem unknown_monotone_defaults :
    (("knowledge", "unknown") ∈
        effectiveAssumptions Claims.decontamination.assumptions_unknown_monotone) ∧
      (("topology", "arbitrary") ∈
        effectiveAssumptions Claims.decontamination.assumptions_unknown_monotone) ∧
      (("timing", "async") ∈
        effectiveAssumptions Claims.decontamination.assumptions_unknown_monotone) := by
  simp [effectiveAssumptions, defaultAssumptions,
    Claims.decontamination.assumptions_unknown_monotone]

/-- The standard variant records the `knowledge` and the `topology` axes, and leaves the
`timing` axis out, which takes its default value, "async". -/
theorem standard_defaults :
    (("knowledge", "known") ∈
        effectiveAssumptions Claims.decontamination.assumptions_trees) ∧
      (("topology", "tree") ∈
        effectiveAssumptions Claims.decontamination.assumptions_trees) ∧
      (("timing", "async") ∈
        effectiveAssumptions Claims.decontamination.assumptions_trees) := by
  simp [effectiveAssumptions, defaultAssumptions,
    Claims.decontamination.assumptions_trees]

end MobilityMatters.Survey.Decontamination
