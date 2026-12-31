module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `compass` of the family `pattern-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PatternFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace pattern_formation
-- The survey's problem `pattern-formation`: Pattern formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section compass
-- Variant "ASYNC with a common compass".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = compass, opacity = transparent, visibility = unlimited. -/
def assumptions_compass : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "compass"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Flocchini2008Arbitrary]** (role "best"), on the variant "ASYNC with a common compass", under the assumptions body = point, faults = none, frames = compass, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introductory and current best (Theorem 4.1): any pattern, any $n$, collision-free, non-rigid moves; the pattern keeps the orientation in which it is given. -/
def obligation_Flocchini2008Arbitrary_compass_0 (M : Model) (hassumptions : M.assumptions = assumptions_compass) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "ASYNC with a common compass" is tight.  No colours. -/
def obligation_optimal_colours_compass (M : Model) (hassumptions : M.assumptions = assumptions_compass) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "ASYNC with a common compass" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end compass

end pattern_formation

end Claims
