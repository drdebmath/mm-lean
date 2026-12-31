module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `equal_groups` of the family `k-grouping`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/KGrouping.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace k_grouping
-- The survey's problem `k-grouping`: k-grouping
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section equal_groups
-- Variant "$k$ groups of equal size".

/-- The variant's assumptions, as the survey records them: body = point, faults = crash, frames = compass, opacity = transparent, visibility = unlimited. -/
def assumptions_equal_groups : Assumptions :=
  [("body", "point"), ("faults", "crash"), ("frames", "compass"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Efrima2009Partition]** (role "best"), on the variant "$k$ groups of equal size", under the assumptions body = point, faults = crash, frames = compass, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: strong multiplicity detection.  Introductory and current best: deterministic, crash-fault tolerant, in every timing model with a full compass. Also crash-tolerant in FSYNC and SSYNC with a half compass (both axis directions, one positive orientation, no chirality), and not crash-tolerant in ASYNC with a half compass. -/
def obligation_Efrima2009Partition_equal_groups_0 (M : Model) (hassumptions : M.assumptions = assumptions_equal_groups) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "$k$ groups of equal size" is tight.  No colours. -/
def obligation_optimal_colours_equal_groups (M : Model) (hassumptions : M.assumptions = assumptions_equal_groups) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "$k$ groups of equal size" is unknown.  Only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end equal_groups

end k_grouping

end Claims
