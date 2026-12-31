module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `map_trees` of the family `collision-free-exploration`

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

section map_trees
-- Variant "Labelled trees, with a map, any number of agents".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = map, node-ids = labelled, start = simultaneous, timing = sync, topology = tree. -/
def assumptions_map_trees : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "map"), ("node-ids", "labelled"), ("start", "simultaneous"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Czyzowicz2017Collisionfree]** (role "best"), on the variant "Labelled trees, with a map, any number of agents", under the assumptions direction = undirected, dynamics = static, knowledge = map, node-ids = labelled, start = simultaneous, timing = sync, topology = tree: - agents, memory -, time n\\Delta.  Introductory and current best (Proposition 3.1, Theorem 3.2): from a colouring of the edges with $\\Delta$ colours, in each round the agents cross the edges of one colour class, which form a matching, so no two agents meet. -/
def obligation_Czyzowicz2017Collisionfree_map_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_map_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.atMost (fun w => (M.size w * M.degree w)))

/-- **Survey lower bound [Czyzowicz2017Collisionfree]** on the measure `time`: at least n\\Delta.  Bottleneck: congestion at a node.  Theorem 3.2: the bound holds for every tree. -/
-- The precondition: $n$ agents, one on every node.
-- The precondition: a node $u$ of degree $\\Delta$: in every round at most one agent enters $u$, and every agent enters $u$ at least $\\Delta$ times because its route is closed and $G$ is a tree (Theorem 3.2).
-- The worst-case lower bound is read with the **growth clause**
-- (`NeedsOmegaTimeT`): for every `N` an admitted instance with `(M.size w * M.degree w) ≥ N`
-- on which the time is at least a constant fraction of it.  Read on one
-- instance it was met by the smallest instance of the variant; the survey's
-- exact constant is not kept (`scripts/formalize.py`, `_growth_time_lb`).
def obligation_lb_Czyzowicz2017Collisionfree_map_trees_0 (M : Model) (hassumptions : M.assumptions = assumptions_map_trees) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.size w * M.degree w))

/-- **Survey optimality**: the measure `colours` of the variant "Labelled trees, with a map, any number of agents" is tight.  No pebbles. -/
-- "No pebbles." is the colour value zero (hub task 38, 14 Nov 2026): the
-- pebbles of this family are its colour measure, and the algorithm of the
-- source places none.  [Czyzowicz2017Collisionfree], p. 3: the agents "cannot communicate"; the model has no pebble.  Solved by Proposition 3.1 and Theorem 3.2, p. 9.
-- In a model of the variant without help every algorithm has zero pebble
-- colours, so the lower half is the count `0 ≤ colours` and the row says that
-- some algorithm meets the goal in every instance it admits; the time is in
-- the result and time rows of the variant, not here.
def obligation_optimal_colours_map_trees (M : Model) (hassumptions : M.assumptions = assumptions_map_trees) : Prop :=
  ColourComplexityIs M 0

/-- **Survey optimality**: the measure `time` of the variant "Labelled trees, with a map, any number of agents" is tight.  Exactly $n\\Delta$ rounds. -/
-- The worst-case lower bound is read with the **growth clause**
-- (`NeedsOmegaTimeT`): for every `N` an admitted instance with `(M.size w * M.degree w) ≥ N`
-- on which the time is at least a constant fraction of it.  Read on one
-- instance it was met by the smallest instance of the variant; the survey's
-- exact constant is not kept (`scripts/formalize.py`, `_growth_time_lb`).
def obligation_optimal_time_map_trees (M : Model) (hassumptions : M.assumptions = assumptions_map_trees) : Prop :=
  ThetaBoundTimeT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.atMost (fun w => (M.size w * M.degree w))) (fun w => (M.size w * M.degree w))

end map_trees

end collision_free_exploration

end Claims
