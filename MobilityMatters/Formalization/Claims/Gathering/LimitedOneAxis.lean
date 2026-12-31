module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `limited_one_axis` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section limited_one_axis
-- Variant "Limited visibility, one common axis, rigid, ASYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = one-axis, movement = rigid, opacity = transparent. -/
def assumptions_limited_one_axis : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "one-axis"), ("movement", "rigid"), ("opacity", "transparent")]

/-- **Survey result [Poudel2021TimeOptimal]** (role "best"), on the variant "Limited visibility, one common axis, rigid, ASYNC", under the assumptions body = point, faults = none, frames = one-axis, movement = rigid, opacity = transparent: - agents, 0 colours, memory -, time O(\\Delta_0).  Conditions the survey records for this result: visibility radius $V = \\sqrt{10}$; two robots are joined when each lies in the axis-aligned $2 \\times 2$ square centred at the other; the initial graph is connected.  Introductory and current best (Theorem 1): a relaxed gathering, all robots on a horizontal segment of length 1 not fixed in advance, in $O(\\Delta_0)$ epochs; robots that occupy one point are not merged. FSYNC $O(g)$, $g$ the diameter (in hops) of the initial visibility graph, was known before. -/
-- The bound(s) time O(\Delta_0) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Poudel2021TimeOptimal_limited_one_axis_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited_one_axis) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Poudel2021TimeOptimal]** on the measure `time`: at least \\Omega(\\Delta_0).  Bottleneck: distance.  
-- The precondition: $\\Delta_0$ = Euclidean diameter of the initial configuration.
-- The bound \\Omega(\\Delta_0) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey optimality**: the measure `colours` of the variant "Limited visibility, one common axis, rigid, ASYNC" is tight.  No colours. -/
def obligation_optimal_colours_limited_one_axis (M : Model) (hassumptions : M.assumptions = assumptions_limited_one_axis) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Limited visibility, one common axis, rigid, ASYNC" is unknown.  $\\Theta(\\Delta_0)$ epochs for the relaxed task (a segment of length 1); no bound is recorded for gathering at a point with one common axis.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Can asynchronous robots with one common axis and limited visibility gather at a point, and in $O(\\Delta_0)$ epochs? [Poudel2021TimeOptimal] reach only a horizontal segment of length 1, because two robots on a horizontal line, disagreeing on east and west, may swap places forever. -/
def open_limited_one_axis_gathering_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited_one_axis) : Prop :=
  QuestionT M (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

end limited_one_axis

end gathering

end Claims
