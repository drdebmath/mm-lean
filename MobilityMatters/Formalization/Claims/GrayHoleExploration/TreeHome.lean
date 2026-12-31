module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_home` of the family `gray-hole-exploration`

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

section tree_home
-- Variant "Trees, face-to-face, component of the home".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = unknown, marking = none, target = home, timing = sync, topology = tree. -/
def assumptions_tree_home : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("target", "home"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Bhattacharya2025Perpetual]** (role "best"), on the variant "Trees, face-to-face, component of the home", under the assumptions direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = unknown, marking = none, target = home, timing = sync, topology = tree: 6 agents, memory O(n\\log\\Delta), time -.  Conditions the survey records for this result: $n$ unknown.  Introductory and current best (Theorem 5 for paths, algorithm Path_PerpExplore-BBH-Home; Theorem 36 for trees): a group of four agents translates a pattern along the tree in the order of an increasing depth-first search, while two agents wait at the home. -/
-- The memory is one O-constant for all instances.  `1 ≤ bits` keeps out the protocols without a
-- state bound, whose `bits` is 0 by convention (`Assemble.GrayHole.bitsOf`).
def obligation_Bhattacharya2025Perpetual_tree_home_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_home) : Prop :=
  ∃ C : ℕ, ∃ alg : M.Algo, M.agents alg ≤ 6 ∧ (∃ w : M.World, M.admits alg w) ∧ ∀ w : M.World, M.admits alg w → M.Solves alg w ∧ 1 ≤ M.bits alg w ∧ M.bits alg w ≤ C * (M.size w * Nat.log2 (M.degree w)) + C

/-- **Survey lower bound [Bhattacharya2025Perpetual]** on the measure `agents`: at least 6.  Bottleneck: indistinguishable gray hole positions.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
-- Theorem 7 (p. 6): paths with at least 145 nodes.
def obligation_lb_Bhattacharya2025Perpetual_tree_home_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_home) : Prop :=
  QuestionOn M (fun w => 145 ≤ M.size w) (Bound.atMost (fun _ => 5)) Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Trees, face-to-face, component of the home" is tight.  Six agents. -/
def obligation_optimal_agents_tree_home (M : Model) (hassumptions : M.assumptions = assumptions_tree_home) : Prop :=
  AgentComplexityIs M 6

-- **Survey optimality**: the measure `memory` of the variant "Trees, face-to-face, component of the home" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end tree_home

end gray_hole_exploration

end Claims
