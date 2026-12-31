module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `anonymous_no_bound` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollisionFreeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace collision_free_exploration
-- The survey's problem `collision-free-exploration`: Collision-free exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section anonymous_no_bound
-- Variant "Anonymous graphs, nothing known".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, start = simultaneous, team = two, timing = sync, vision = radius-2. -/
def assumptions_anonymous_no_bound : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("start", "simultaneous"), ("team", "two"), ("timing", "sync"), ("vision", "radius-2")]

/-- **Survey lower bound [Bhagat2025Deterministic]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: a ring whose ports are numbered $0, 1, 0, 1, \\dots$ clockwise, with the agents started together, each one more than the vision radius away from the next: in every round all agents see the same thing and none sees another, so an algorithm that stops after a fixed number of rounds leaves nodes of large enough rings unvisited (Section 4).
-- The precondition: holds for any number of agents and any vision radius.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_no_bound) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Anonymous graphs, nothing known" is impossible.  Impossible without pebbles. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_colours_anonymous_no_bound (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_no_bound) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Anonymous graphs, nothing known" is impossible.  For every team and vision. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_anonymous_no_bound (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_no_bound) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

end anonymous_no_bound

end collision_free_exploration

end Claims
