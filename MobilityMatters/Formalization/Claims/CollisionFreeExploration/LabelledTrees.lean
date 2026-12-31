module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled_trees` of the family `collision-free-exploration`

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

section labelled_trees
-- Variant "Labelled trees, no knowledge, any number of agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, node-ids = labelled, start = simultaneous, timing = sync, topology = tree. -/
def assumptions_labelled_trees : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("start", "simultaneous"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Czyzowicz2017Collisionfree]** (role "best"), on the variant "Labelled trees, no knowledge, any number of agents", under the assumptions direction = undirected, dynamics = static, node-ids = labelled, start = simultaneous, timing = sync, topology = tree: - agents, memory -, time O(n^2).  Introductory and current best (Theorem 4.1): an edge is coloured by the sum of the identifiers of its ends, which every agent sees; in phases that double a bound on the identifiers, the agents cross the edges of one colour at a time, and at the end every agent retraces its moves. -/
def obligation_Czyzowicz2017Collisionfree_labelled_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))

/-- **Survey lower bound [Czyzowicz2017Collisionfree]** on the measure `time`: at least \\Omega(n^2).  Bottleneck: congestion at a node.   -/
-- The precondition: a star: even with a map, $n\\Delta = n(n-1)$ rounds are needed (Theorem 3.2).
def obligation_lb_Czyzowicz2017Collisionfree_labelled_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled_trees) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.size w ^ 2))

/-- **Survey optimality**: the measure `colours` of the variant "Labelled trees, no knowledge, any number of agents" is tight.  No pebbles. -/
-- "No pebbles." is the colour value zero (hub task 38, 14 Nov 2026): the
-- pebbles of this family are its colour measure, and the algorithm of the
-- source places none.  [Czyzowicz2017Collisionfree], p. 3: the agents "cannot communicate"; the model has no pebble.  Solved by Theorem 4.1, p. 14.
-- In a model of the variant without help every algorithm has zero pebble
-- colours, so the lower half is the count `0 ≤ colours` and the row says that
-- some algorithm meets the goal in every instance it admits; the time is in
-- the result and time rows of the variant, not here.
def obligation_optimal_colours_labelled_trees (M : Model) (hassumptions : M.assumptions = assumptions_labelled_trees) : Prop :=
  ColourComplexityIs M 0

/-- **Survey optimality**: the measure `time` of the variant "Labelled trees, no knowledge, any number of agents" is tight.  $\\Theta(n^2)$ in the worst case over trees with $n$ nodes. -/
def obligation_optimal_time_labelled_trees (M : Model) (hassumptions : M.assumptions = assumptions_labelled_trees) : Prop :=
  ThetaBoundTimeT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2))) (fun w => (M.size w ^ 2))

end labelled_trees

end collision_free_exploration

end Claims
