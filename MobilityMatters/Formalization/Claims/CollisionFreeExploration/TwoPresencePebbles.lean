module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_presence_pebbles` of the family `collision-free-exploration`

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

section two_presence_pebbles
-- Variant "Two agents sensing presence, with coloured pebbles".

/-- The variant's assumptions, as the survey records them: coverage = team, direction = undirected, dynamics = static, help = pebbles, knowledge = exact-n, team = two, timing = sync, vision = presence. -/
def assumptions_two_presence_pebbles : Assumptions :=
  [("coverage", "team"), ("direction", "undirected"), ("dynamics", "static"), ("help", "pebbles"), ("knowledge", "exact-n"), ("team", "two"), ("timing", "sync"), ("vision", "presence")]

/-- **Survey result [Das2025Collisionfree]** (role "best"), on the variant "Two agents sensing presence, with coloured pebbles", under the assumptions coverage = team, direction = undirected, dynamics = static, help = pebbles, knowledge = exact-n, team = two, timing = sync, vision = presence: - agents, 3 colours, memory -, time O(\\Delta^D).  Introductory and current best (Theorem 2.2): the pebbles break the symmetry between the start nodes and mark safe routes; the time is exponential in the diameter (Section 2.3). -/
def obligation_Das2025Collisionfree_two_presence_pebbles_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_presence_pebbles) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.bigO (fun w => (M.degree w ^ M.diameter w)))

/-- **Survey lower bound [Das2025Collisionfree]** on the measure `colours`: at least 2.  Bottleneck: symmetry breaking.   -/
-- The precondition: three graphs, each a 4-cycle with a chord between the two start nodes and differently numbered ports, which the agents cannot tell apart at the start: with pebbles of one colour, every algorithm collides or leaves a node unvisited in one of them (Lemma 2.1 for pebbles on both start nodes or on neither, Theorem 2.1).
-- Uniform lower bound: no algorithm within this colour bound solves every
-- admitted instance in the team class; colours are measured per instance.
def obligation_lb_Das2025Collisionfree_two_presence_pebbles_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_presence_pebbles) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Two agents sensing presence, with coloured pebbles" is gap.  2 or 3. -/
-- The survey records "2 or 3": pebbles of three colours suffice and of one colour do
-- not; whether two suffice is open.  Upper half: [Das2025Collisionfree], Theorem 2.2,
-- p. 28 (time exponential in the diameter).  Lower half: [Das2025Collisionfree],
-- Lemma 2.1, p. 6, and Theorem 2.1, p. 7 (three graphs the agents cannot tell apart).
-- The statement is the conjunction of: `obligation_Das2025Collisionfree_two_presence_pebbles_0`, `obligation_lb_Das2025Collisionfree_two_presence_pebbles_0`.
def obligation_optimal_colours_two_presence_pebbles (M : Model) (hassumptions : M.assumptions = assumptions_two_presence_pebbles) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 3)) (Bound.finite) (Bound.bigO (fun w => (M.degree w ^ M.diameter w))) ∧ QuestionT M Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Two agents sensing presence, with coloured pebbles" is unknown.  Exponential; no lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Do two colours suffice on every graph [Das2025Collisionfree]? -/
def open_two_presence_pebbles_collision_free_exploration_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_presence_pebbles) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

-- **Open question of the survey**: How fast can two agents explore with three colours [Das2025Collisionfree]?
-- Not stated (reviewed open question, hub task 186): the source names no target bound.
-- [Das2025Collisionfree] Conclusion, p. 32: "it remains to investigate what is the fastest
-- algorithm" with three colours; the time O(Delta^D) of the variant's result is a remark
-- (Section 2.3, p. 29), and no lower bound is known, so the question is an optimisation
-- question with no bound to state.  The generic reading `QuestionT M (Bound.atMost 2)
-- (Bound.atMost 3) Bound.finite Bound.finite` dropped the time: it says that no algorithm
-- with at most three colours explores, which Theorem 2.2 (p. 28) refutes, the team class
-- `atMost 2` covering every admitted instance (`TeamOk .two`, k = 2).

end two_presence_pebbles

end collision_free_exploration

end Claims
