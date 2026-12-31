module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_radius_1` of the family `collision-free-exploration`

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

section two_radius_1
-- Variant "Two agents, anonymous graphs, vision of radius 1".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = bound-n, team = two, timing = sync, vision = radius-1. -/
def assumptions_two_radius_1 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "bound-n"), ("team", "two"), ("timing", "sync"), ("vision", "radius-1")]

/-- **Survey lower bound [Bhagat2025Deterministic]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: any star, with the agents on two leaves: both see the same thing until one moves, and the adversary delays one agent's wake-up so that both reach the centre in the same round (Section 4).
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
def obligation_lb_Bhagat2025Deterministic_two_radius_1_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_radius_1) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Two agents, anonymous graphs, vision of radius 1" is impossible.  Impossible without pebbles. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_colours_two_radius_1 (M : Model) (hassumptions : M.assumptions = assumptions_two_radius_1) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `time` of the variant "Two agents, anonymous graphs, vision of radius 1" is impossible.  On every star. -/
-- The survey records this measure as impossible: no algorithm meets the
-- goal of the variant, whatever this measure is.
def obligation_optimal_time_two_radius_1 (M : Model) (hassumptions : M.assumptions = assumptions_two_radius_1) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

end two_radius_1

end collision_free_exploration

end Claims
