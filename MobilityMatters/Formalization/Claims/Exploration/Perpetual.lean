module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `perpetual` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section perpetual
-- Variant "Arbitrary graphs, perpetual exploration".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, termination = perpetual. -/
def assumptions_perpetual : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("termination", "perpetual")]

/-- **Survey result [Fraigniaud2005Automaton]** (role "best"), on the variant "Arbitrary graphs, perpetual exploration", under the assumptions direction = undirected, dynamics = static, termination = perpetual: - agents, memory O(D\\log\\Delta), time -.  Introductory and current best (Increasing-DFS, Theorem 6 and Corollary 7): depth-first searches of depth $1, 2, 3, \\dots$; no knowledge of $D$ or $\\Delta$ is needed. The bound is the memory used until exploration is complete; by Theorem 8 any agent that explores all graphs uses unboundedly many states over time. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Fraigniaud2005Automaton_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_perpetual) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.diameter w * Nat.log2 (M.degree w)))) (Bound.finite)

/-- **Survey lower bound [Fraigniaud2005Automaton]** on the measure `memory`: at least \\Omega(D\\log\\Delta).  Bottleneck: trap graphs.  Corollary 3 gives $\\lceil\\log n\\rceil$ bits directly: for every $K$-state agent there is a planar trap with at most $K+1$ nodes (Theorem 2; with loops and multiple edges, or $K+\\Delta+2$ nodes for simple graphs). Earlier: no finite automaton explores all mazes [Budach1978Labyrinths]; no finite team of automata explores all cubic planar graphs [Rollik1980Planar]. -/
-- The precondition: deterministic agent, no knowledge of the graph.
-- The precondition: degree $\\Delta \\ge 3$; the traps are planar.
-- The precondition: Theorem 4 and Corollary 5: for every $K$-state agent there is a planar trap of degree $\\Delta$ and diameter $O(\\log K/\\log\\Delta)$.
def obligation_lb_Fraigniaud2005Automaton_perpetual_0 (M : Model) (hassumptions : M.assumptions = assumptions_perpetual) : Prop :=
  NeedsOmega M (fun alg w => M.bits alg w) (fun w => (M.diameter w * Nat.log2 (M.degree w)))

/-- **Survey optimality**: the measure `memory` of the variant "Arbitrary graphs, perpetual exploration" is tight.  $\\Theta(D\\log\\Delta)$ bits in the worst case over graphs of diameter $D$ and degree $\\Delta$. -/
-- Read on the admitted instances (`ThetaBoundT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_memory_perpetual (M : Model) (hassumptions : M.assumptions = assumptions_perpetual) : Prop :=
  ThetaBoundT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.diameter w * Nat.log2 (M.degree w)))) (Bound.finite) (fun alg w => M.bits alg w) (fun w => (M.diameter w * Nat.log2 (M.degree w)))

-- **Survey optimality**: the measure `time` of the variant "Arbitrary graphs, perpetual exploration" is unknown.  The paper does not study time (\"time is not an issue in our approach\").
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: What is the time of memory-optimal perpetual exploration, and is there a trade-off between memory and time?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end perpetual

end exploration

end Claims
