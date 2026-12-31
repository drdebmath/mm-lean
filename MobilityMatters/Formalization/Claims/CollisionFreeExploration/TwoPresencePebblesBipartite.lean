module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_presence_pebbles_bipartite` of the family `collision-free-exploration`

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

section two_presence_pebbles_bipartite
-- Variant "Two agents sensing presence, with coloured pebbles, bipartite graphs".

/-- The variant's assumptions, as the survey records them: coverage = team, direction = undirected, dynamics = static, help = pebbles, knowledge = exact-n, team = two, timing = sync, topology = bipartite, vision = presence. -/
def assumptions_two_presence_pebbles_bipartite : Assumptions :=
  [("coverage", "team"), ("direction", "undirected"), ("dynamics", "static"), ("help", "pebbles"), ("knowledge", "exact-n"), ("team", "two"), ("timing", "sync"), ("topology", "bipartite"), ("vision", "presence")]

/-- **Survey result [Das2025Collisionfree]** (role "best"), on the variant "Two agents sensing presence, with coloured pebbles, bipartite graphs", under the assumptions coverage = team, direction = undirected, dynamics = static, help = pebbles, knowledge = exact-n, team = two, timing = sync, topology = bipartite, vision = presence: - agents, 2 colours, memory -, time \\mathrm{poly}(n).  Introductory and current best (Theorem 2.3): the agents follow a universal exploration sequence for $n$ nodes, and the two colours and the bipartition keep them apart; every node is visited by both agents. -/
-- The survey writes the time as a polynomial of unstated degree (or a soft-O,
-- `\\mathrm{poly}(n)`), so the bound has an existential exponent `p`: the time is
-- `O((M.size + 1) ^ p)` for one `p`.
def obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_presence_pebbles_bipartite) : Prop :=
  ∃ p : ℕ, ClaimT M (Bound.finite) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.bigO (fun w => (M.size w + 1) ^ p))

/-- **Survey lower bound [Das2025Collisionfree]** on the measure `colours`: at least 1.  Bottleneck: symmetry breaking.   -/
-- The precondition: without pebbles the path of three nodes, which is bipartite, cannot be explored (Section 1.2).
-- Uniform lower bound: no algorithm within this colour bound solves every
-- admitted instance in the team class; colours are measured per instance.
def obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_presence_pebbles_bipartite) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Two agents sensing presence, with coloured pebbles, bipartite graphs" is gap.  1 or 2. -/
-- The survey records "1 or 2": pebbles of two colours suffice on bipartite graphs and
-- no pebble does not; whether one colour suffices is open.  Upper half:
-- [Das2025Collisionfree], Theorem 2.3, p. 30 (polynomial time).  Lower half: without
-- pebbles the path of three nodes cannot be explored ([Das2025Collisionfree],
-- Section 1.2, as the survey records it).
-- The statement is the conjunction of: `obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0`, `obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0`.
def obligation_optimal_colours_two_presence_pebbles_bipartite (M : Model) (hassumptions : M.assumptions = assumptions_two_presence_pebbles_bipartite) : Prop :=
  (∃ p : ℕ, ClaimT M (Bound.finite) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.bigO (fun w => (M.size w + 1) ^ p))) ∧ QuestionT M Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Two agents sensing presence, with coloured pebbles, bipartite graphs" is unknown.  No lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end two_presence_pebbles_bipartite

end collision_free_exploration

end Claims
