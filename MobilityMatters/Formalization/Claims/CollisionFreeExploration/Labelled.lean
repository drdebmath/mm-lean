module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled` of the family `collision-free-exploration`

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

section labelled
-- Variant "Labelled graphs, no knowledge, any number of agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, node-ids = labelled, start = simultaneous, timing = sync. -/
def assumptions_labelled : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("start", "simultaneous"), ("timing", "sync")]

/-- **Survey result [Czyzowicz2017Collisionfree]** (role "best"), on the variant "Labelled graphs, no knowledge, any number of agents", under the assumptions direction = undirected, dynamics = static, node-ids = labelled, start = simultaneous, timing = sync: - agents, memory -, time O(n^5\\log n).  Introductory and current best (Theorem 4.2): the tree algorithm with universal exploration sequences in place of the tree traversal. -/
def obligation_Czyzowicz2017Collisionfree_labelled_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => ((M.size w ^ 5) * Nat.log2 (M.size w))))

/-- **Survey lower bound [Czyzowicz2017Collisionfree]** on the measure `time`: at least \\Omega(n^2).  Bottleneck: congestion at a node.   -/
-- The precondition: a star, as on trees (Theorem 3.2).
def obligation_lb_Czyzowicz2017Collisionfree_labelled_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.size w ^ 2))

/-- **Survey optimality**: the measure `colours` of the variant "Labelled graphs, no knowledge, any number of agents" is tight.  No pebbles. -/
-- "No pebbles." is the colour value zero (hub task 38, 14 Nov 2026): the
-- pebbles of this family are its colour measure, and the algorithm of the
-- source places none.  [Czyzowicz2017Collisionfree], p. 3: the agents "cannot communicate"; the model has no pebble.  Solved by Theorem 4.2, p. 16.
-- In a model of the variant without help every algorithm has zero pebble
-- colours, so the lower half is the count `0 ≤ colours` and the row says that
-- some algorithm meets the goal in every instance it admits; the time is in
-- the result and time rows of the variant, not here.
def obligation_optimal_colours_labelled (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "Labelled graphs, no knowledge, any number of agents" is gap.  $O(n^5\\log n)$ against $\\Omega(n^2)$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close $O(n^5\\log n)$ against $\\Omega(n^2)$ for agents without a map on graphs with labelled nodes.
-- Not stated (hub task 185, coordinator ruling of 19 Nov 2026, R5): the question names no
-- target bound.  It is the survey's own, read off [Czyzowicz2017Collisionfree] Table 1 (p. 3
-- printed; PDF p. 4): the gap between Theorem 4.2 (O(n^5 log n), p. 15 printed; PDF p. 16)
-- and the star bound of Theorem 3.2 (Omega(n^2), p. 8 printed; PDF p. 9).  The source poses
-- no such question (§5 Final remarks, pp. 15-16 printed; PDF pp. 16-17).  The two bounds are
-- the result and lower-bound rows of the variant; it was the placeholder `True`.

end labelled

end collision_free_exploration

end Claims
