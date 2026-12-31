module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `limited_compass_rigid` of the family `gathering`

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

section limited_compass_rigid
-- Variant "Limited visibility with a compass, rigid, ASYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = compass, movement = rigid, opacity = transparent. -/
def assumptions_limited_compass_rigid : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "compass"), ("movement", "rigid"), ("opacity", "transparent")]

/-- **Survey result [Poudel2021TimeOptimal]** (role "best"), on the variant "Limited visibility with a compass, rigid, ASYNC", under the assumptions body = point, faults = none, frames = compass, movement = rigid, opacity = transparent: - agents, 0 colours, memory -, time O(\\Delta_0).  Conditions the survey records for this result: visibility radius $V = \\sqrt{10}$; two robots are joined when each lies in the axis-aligned $2 \\times 2$ square centred at the other; the initial graph is connected.  Current best (Theorem 3): all robots gather at one point in $O(\\Delta_0)$ epochs; robots that occupy one point are not merged. Finite-time gathering in this setting already follows from the non-rigid algorithm of [Flocchini2005Limited]. -/
-- The bound(s) time O(\Delta_0) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Poudel2021TimeOptimal_limited_compass_rigid_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited_compass_rigid) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Poudel2021TimeOptimal]** on the measure `time`: at least \\Omega(\\Delta_0).  Bottleneck: distance.  
-- The precondition: $\\Delta_0$ = Euclidean diameter of the initial configuration.
-- The precondition: called the trivial lower bound in [Poudel2021TimeOptimal]: a robot moves at most a constant distance per cycle, inside its axis-aligned $2 \\times 2$ square.
-- The bound \\Omega(\\Delta_0) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey optimality**: the measure `colours` of the variant "Limited visibility with a compass, rigid, ASYNC" is tight.  No colours. -/
def obligation_optimal_colours_limited_compass_rigid (M : Model) (hassumptions : M.assumptions = assumptions_limited_compass_rigid) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Limited visibility with a compass, rigid, ASYNC" is tight.  $\\Theta(\\Delta_0)$ epochs.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Open question of the survey**: Does $O(\\Delta_0)$-epoch gathering need rigid moves, or a visibility radius larger than the connectivity range [Poudel2021TimeOptimal]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end limited_compass_rigid

end gathering

end Claims
