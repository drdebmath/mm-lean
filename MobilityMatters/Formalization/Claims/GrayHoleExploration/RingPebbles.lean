module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ring_pebbles` of the family `gray-hole-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GrayHoleExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gray_hole_exploration
-- The survey's problem `gray-hole-exploration`: Perpetual exploration with a gray hole
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ring_pebbles
-- Variant "Ring, pebbles, co-located agents, known $n$".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = n, marking = tokens, timing = sync, topology = ring. -/
def assumptions_ring_pebbles : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "n"), ("marking", "tokens"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Goswami2025Perpetual]** (role "best"), on the variant "Ring, pebbles, co-located agents, known $n$", under the assumptions direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = n, marking = tokens, timing = sync, topology = ring: 3 agents, memory O(\\log n), time -.  Conditions the survey records for this result: oriented ring; $n$ known; two pebbles at the home; agents see the identifiers of the agents on their node.  Introductory and current best (Theorems 7 and 8, algorithm PerpExplore-Coloc-Pbl). -/
-- The size n is known, so an algorithm is written for one n and admits only rings of that size:
-- the row asks for an algorithm **for every n ≥ 3** (one algorithm for n = 3 alone would meet a
-- plain claim).
-- The memory is one O-constant for all instances.  `1 ≤ bits` keeps out the protocols without a
-- state bound, whose `bits` is 0 by convention (`Assemble.GrayHole.bitsOf`).
-- Two pebbles in total, at the home (Theorems 7 and 8, pp. 7 and 9).
def obligation_Goswami2025Perpetual_ring_pebbles_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_pebbles) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∃ alg : M.Algo, M.agents alg ≤ 3 ∧ (∃ w : M.World, M.admits alg w ∧ M.size w = n) ∧ ∀ w : M.World, M.admits alg w → M.size w = n → M.Solves alg w ∧ 1 ≤ M.bits alg w ∧ M.bits alg w ≤ C * Nat.log2 (M.size w) + C

/-- **Survey lower bound [Goswami2025Perpetual]** on the measure `agents`: at least 3.  Bottleneck: indistinguishable gray hole positions.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
def obligation_lb_Goswami2025Perpetual_ring_pebbles_0 (M : Model) (hassumptions : M.assumptions = assumptions_ring_pebbles) : Prop :=
  QuestionOn M (fun w => 4 ≤ M.size w) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Ring, pebbles, co-located agents, known $n$" is tight.  Three agents. -/
-- The size n is known, so the number of agents is read for every size n ≥ 4 (n = 3 needs
-- fewer: [Bhattacharya2026GrayHole] Propositions 1 and 2).
def obligation_optimal_agents_ring_pebbles (M : Model) (hassumptions : M.assumptions = assumptions_ring_pebbles) : Prop :=
  ∀ n : ℕ, 4 ≤ n → AgentComplexityIsOn M (fun w => M.size w = n) 3

-- **Survey optimality**: the measure `memory` of the variant "Ring, pebbles, co-located agents, known $n$" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end ring_pebbles

end gray_hole_exploration

end Claims
