module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `one_axis` of the family `pattern-formation`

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

section one_axis
-- Variant "ASYNC with one common axis".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, opacity = transparent, visibility = unlimited. -/
def assumptions_one_axis : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Flocchini2008Arbitrary]** (role "best"), on the variant "ASYNC with one common axis", under the assumptions body = point, faults = none, frames = one-axis, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: odd $n$.  Introductory and current best (Result 2, Theorem 5.1): any pattern for odd $n$. For even $n$ the formable patterns are characterised exactly (Result 3, Theorem 6.2). -/
-- The source's team restriction is part of the covered team class.
def obligation_Flocchini2008Arbitrary_one_axis_0 (M : Model) (hassumptions : M.assumptions = assumptions_one_axis) : Prop :=
  ClaimT M (Bound.atLeast (fun w => if M.team w % 2 = 0 then M.team w + 1 else 0)) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Flocchini2008Arbitrary]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.  
-- The precondition: even $n$, for some initial configurations and patterns (Corollary 2.1).
-- The precondition: leader election is impossible for even $n$ (Theorem 2.2): robots placed symmetrically about a line parallel to the common axis, with mirrored local coordinate systems and partners activated together, stay symmetric (an SSYNC scheduler, so it holds in ASYNC too).
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

/-- **Survey optimality**: the measure `colours` of the variant "ASYNC with one common axis" is tight.  No colours. -/
-- The source's team restriction is part of the covered team class.
def obligation_optimal_colours_one_axis (M : Model) (hassumptions : M.assumptions = assumptions_one_axis) : Prop :=
  ColourComplexityIsT M 0 (Bound.atLeast (fun w => if M.team w % 2 = 0 then M.team w + 1 else 0))

-- **Survey optimality**: the measure `time` of the variant "ASYNC with one common axis" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end one_axis

end pattern_formation

end Claims
