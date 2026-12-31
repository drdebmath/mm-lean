module

public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `two_radius_2` of the family `collision-free-exploration`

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

section two_radius_2
-- Variant "Two agents, anonymous graphs, vision of radius 2".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = bound-n, team = two, timing = sync, vision = radius-2. -/
def assumptions_two_radius_2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "bound-n"), ("team", "two"), ("timing", "sync"), ("vision", "radius-2")]

/-- **Survey result [Bhagat2025Deterministic]** (role "introductory"), on the variant "Two agents, anonymous graphs, vision of radius 2", under the assumptions direction = undirected, dynamics = static, knowledge = bound-n, team = two, timing = sync, vision = radius-2: - agents, memory -, time O(X(n)\\log n).  Theorem 3.1: each agent follows a single-agent exploration walk; when the agents come within distance 2 they synchronise and then take turns, each step of the walk costing $O(\\log n)$ rounds of signalling by moves. Any single-agent procedure can be used. -/
-- Restated by review (coordinator, 27 Dec 2026): `O(R(N) log N)` rounds ([Bhagat2025Deterministic]
-- Theorem 3.1, p. 15), for every single-agent exploration, `R(N)` its time and `N` the known bound.
-- `explores R` says: some deterministic single-agent exploration, told a bound `N`, explores every
-- connected graph with at most `N` nodes within `R N` rounds and stops.  It reads the radius-2 view of
-- the agent, with the other agent left out.  `R` comes before the claim, so the algorithm may depend
-- on the exploration, as in the source.  `explores` and `knownBound` are pinned at the model
-- (`ROW_BINDINGS`).
def obligation_Bhagat2025Deterministic_two_radius_2_0 (M : Model) (hassumptions : M.assumptions = assumptions_two_radius_2) (explores : (ℕ → ℕ) → Prop) (knownBound : M.World → ℕ) : Prop :=
  ∀ R : ℕ → ℕ, explores R →
      ClaimT M (Bound.finite) (Bound.finite) (Bound.finite)
        (Bound.bigO (fun w => R (knownBound w) * Nat.log 2 (knownBound w)))

/-- **Survey result [Papin2026Deterministic]** (role "best"), on the variant "Two agents, anonymous graphs, vision of radius 2", under the assumptions direction = undirected, dynamics = static, knowledge = bound-n, team = two, timing = sync, vision = radius-2: - agents, memory -, time O(X(n)).  Conditions the survey records for this result: vision of radius 2 (the model section says nodes at distance less than 2; see the notes).  Theorem 9.1: at most $6X(n) + O(1)$ rounds after the later wake-up, by a priority rule that lets both agents move in the same round. The paper also reports that the stopping procedure of [Bhagat2025Deterministic] can lead to a collision when the agents finish their walks in different rounds (Section 3). Not checked here. -/
-- Restated by review (coordinator, 27 Dec 2026): `O(R(N))` rounds after the later wake-up
-- ([Papin2026Deterministic] Theorem 9.1, PDF p. 12), for every single-agent exploration, `R(N)` its
-- time and `N` the known bound.  The source's constant 6 is not in the row.
-- `explores R` says: some deterministic single-agent exploration, told a bound `N`, explores every
-- connected graph with at most `N` nodes within `R N` rounds and stops.  It reads the radius-2 view of
-- the agent, with the other agent left out.  `R` comes before the claim, so the algorithm may depend
-- on the exploration, as in the source.  `explores` and `knownBound` are pinned at the model
-- (`ROW_BINDINGS`).
def obligation_Papin2026Deterministic_two_radius_2_1 (M : Model) (hassumptions : M.assumptions = assumptions_two_radius_2) (explores : (ℕ → ℕ) → Prop) (knownBound : M.World → ℕ) : Prop :=
  ∀ R : ℕ → ℕ, explores R →
      ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => R (knownBound w)))

/-- **Survey optimality**: the measure `colours` of the variant "Two agents, anonymous graphs, vision of radius 2" is tight.  No pebbles. -/
-- "No pebbles." is the colour value zero (hub task 38, 14 Nov 2026): the
-- pebbles of this family are its colour measure, and the algorithm of the
-- source places none.  [Bhagat2025Deterministic], p. 2, and [Papin2026Deterministic], p. 4: the agents "cannot mark" nodes.  Solved by [Bhagat2025Deterministic], Theorem 3.1, p. 15, and [Papin2026Deterministic], Theorem 9.1, p. 12.
-- In a model of the variant without help every algorithm has zero pebble
-- colours, so the lower half is the count `0 ≤ colours` and the row says that
-- some algorithm meets the goal in every instance it admits; the time is in
-- the result and time rows of the variant, not here.
def obligation_optimal_colours_two_radius_2 (M : Model) (hassumptions : M.assumptions = assumptions_two_radius_2) : Prop :=
  ColourComplexityIs M 0

-- **Survey optimality**: the measure `time` of the variant "Two agents, anonymous graphs, vision of radius 2" is unknown.  No lower bound beyond exploring by one agent, which no collision-free algorithm can beat [Bhagat2025Deterministic].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Can two agents explore without collisions as fast as one agent explores alone? Asked by [Bhagat2025Deterministic]; [Papin2026Deterministic] claims a constant factor.
-- Not stated (hub task 187, ruling of 18 Nov 2026).  The question compares the time of two
-- agents with the single-agent exploration time X(N) ([Bhagat2025Deterministic] Conclusion,
-- p.16: "whose complexity is the same as that of the best exploration by a single agent";
-- [Papin2026Deterministic] Sect. 10, p.12: a "1 + o(1) multiplicative overhead"), and the
-- model has no single-agent exploration time.  The previous reading, `QuestionT M (atMost 2)
-- finite finite finite`, asked that no algorithm solve the variant at all: the team class
-- covers every admitted instance (`TeamShapes.open_two_radius_2_0_iff_finite`), so
-- [Papin2026Deterministic] Theorem 9.1 refutes it.  Up to a constant factor Papin answers
-- the question, if its proof is correct.

-- **Open question of the survey**: For which number of agents below $n$ is collision-free exploration of anonymous graphs feasible, and with which vision radius [Bhagat2025Deterministic]?
-- Not stated (hub task 187, ruling of 18 Nov 2026).  The question is about teams of k > 2
-- agents ([Bhagat2025Deterministic] Conclusion, p.16: "not even clear if the task is
-- feasible whenever the number of agents is smaller than the number of nodes ... what is the
-- minimum vision radius"), outside this two-agent variant; it was the placeholder `True`.

end two_radius_2

end collision_free_exploration

end Claims
