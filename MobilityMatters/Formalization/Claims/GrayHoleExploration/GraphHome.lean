module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `graph_home` of the family `gray-hole-exploration`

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

section graph_home
-- Variant "Arbitrary graphs, face-to-face, component of the home".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = unknown, marking = none, target = home, timing = sync, topology = arbitrary. -/
def assumptions_graph_home : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("hole", "byzantine"), ("initial", "rooted"), ("knowledge", "unknown"), ("marking", "none"), ("target", "home"), ("timing", "sync"), ("topology", "arbitrary")]

/-- **Survey result [Bhattacharya2025Perpetual]** (role "best"), on the variant "Arbitrary graphs, face-to-face, component of the home", under the assumptions direction = undirected, dynamics = static, faults = none, hole = byzantine, initial = rooted, knowledge = unknown, marking = none, target = home, timing = sync, topology = arbitrary: 3\\Delta+3 agents, memory O(n\\Delta\\log n), time -.  Conditions the survey records for this result: $n$ unknown.  Introductory and current best (Theorem 12, algorithm Graph_PerpExplore-BBH-Home): a group builds a map by BFS-Tree-Construction; after a loss, agents settle as anchors on the neighbours of the gray hole in the home component and block the edges into it, losing at most two agents per neighbour. Remark 65: $O(n^3\\Delta^2)$ rounds to anchor every port. -/
-- Theorem 12 (pp. 15 and 56), read per degree class: for every d, one algorithm with at most
-- 3d + 3 agents explores every graph of maximum degree at most d.
-- The memory is one O-constant for all instances.  `1 ≤ bits` keeps out the protocols without a
-- state bound, whose `bits` is 0 by convention (`Assemble.GrayHole.bitsOf`).
def obligation_Bhattacharya2025Perpetual_graph_home_0 (M : Model) (hassumptions : M.assumptions = assumptions_graph_home) : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ alg : M.Algo, M.agents alg ≤ 3 * d + 3 ∧ (∃ w : M.World, M.admits alg w ∧ M.degree w ≤ d) ∧ ∀ w : M.World, M.admits alg w → M.degree w ≤ d → M.Solves alg w ∧ 1 ≤ M.bits alg w ∧ M.bits alg w ≤ C * (M.size w * d * Nat.log2 (M.size w)) + C

/-- **Survey lower bound [Bhattacharya2025Perpetual]** on the measure `agents`: at least 2\\Delta-1.  Bottleneck: adversarial port labelling.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
-- Theorem 10 (p. 10): for every Δ ≥ 4 a class of graphs of maximum degree Δ.
def obligation_lb_Bhattacharya2025Perpetual_graph_home_0 (M : Model) (hassumptions : M.assumptions = assumptions_graph_home) : Prop :=
  ∀ d : ℕ, 4 ≤ d → QuestionOn M (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => 2 * d - 2)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Bhattacharya2025Perpetual]** on the measure `agents`: at least \\Delta+1.  Bottleneck: agents lost in the black hole.   -/
-- The statement is the uniform one: every algorithm within the bound fails on some admitted
-- instance of the class.  Per instance it is false: an instance fixes the gray hole, and a
-- protocol written for it explores the safe path with one agent (`GrayHole.nonvacuous`).
-- Theorem 66 (p. 57).
def obligation_lb_Bhattacharya2025Perpetual_graph_home_1 (M : Model) (hassumptions : M.assumptions = assumptions_graph_home) : Prop :=
  ∀ d : ℕ, 4 ≤ d → QuestionOn M (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => d)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Arbitrary graphs, face-to-face, component of the home" is tight.  $\\Theta(\\Delta)$: $2\\Delta-1$ against $3\\Delta+3$, a factor $3/2$ in the leading term.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `memory` of the variant "Arbitrary graphs, face-to-face, component of the home" is unknown.  No lower bound on memory is recorded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between $2\\Delta-1$ and $3\\Delta+3$ agents in arbitrary graphs, face-to-face and without knowledge of the graph.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Does exploring some component need fewer agents than exploring the component of the home in arbitrary graphs, as in trees (four against six)?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: How many agents are needed in arbitrary graphs when the agents know $n$, or a map? The lower bound $2\\Delta-1$ needs that $n$ is unknown.
-- Not stated (hub task 2491, ruling of 9 Dec 2026): the question is about agents that know n or a
-- map, another knowledge level, and the numbers grow with the maximum degree.

end graph_home

end gray_hole_exploration

end Claims
