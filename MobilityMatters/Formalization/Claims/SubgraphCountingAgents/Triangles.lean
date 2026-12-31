module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `triangles` of the family `subgraph-counting-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/SubgraphCountingAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace subgraph_counting_agents
-- The survey's problem `subgraph-counting-agents`: Triangle and butterfly counting by agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section triangles
-- Variant "Triangle counting".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync. -/
def assumptions_triangles : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Chand2026Triangle]** (role "best"), on the variant "Triangle counting", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync: - agents, memory O(\\Delta\\log L), time O(n\\log^2 n + \\Delta\\log L).  Introductory and current best (Theorem 2): dispersion, leader election and a spanning tree in $O(n\\log^2 n)$ rounds, then per-node and per-edge counts in $O(\\Delta\\log L)$ rounds and the total in $O(n+\\Delta\\log L)$. Applications: truss decomposition in $O(m\\Delta\\log L + mD)$ rounds with $O(\\Delta^2\\log L)$ bits; triangle centrality and local clustering coefficients in $O(\\Delta\\log L)$ rounds. -/
-- Reviewed rewriting of the survey's memory (`VALUE_REWRITE`): `O(\\Delta\\log L)` is read as
-- `O(\\Delta\\log n)`: [Chand2026Triangle] §III p. 3 and Theorem 2, IDs in [0, n^c], so
-- log λ = O(log n) (label space `.powTeam 2`, only c = 2 formalised; hub task 318).
-- Reviewed rewriting of the survey's time (`VALUE_REWRITE`): `O(n\\log^2 n + \\Delta\\log L)` is read as
-- `O(n\\log^2 n + \\Delta\\log n)`: [Chand2026Triangle] §III p. 3 and Theorem 2, IDs in
-- [0, n^c], so log λ = O(log n) (label space `.powTeam 2`, only c = 2 formalised; hub task
-- 318).
-- The precondition k = n of the source is an instance predicate.
def obligation_Chand2026Triangle_triangles_0 (M : Model) (hassumptions : M.assumptions = assumptions_triangles) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => (M.degree w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => ((M.size w * (Nat.log2 (M.size w) ^ 2)) + (M.degree w * Nat.log2 (M.size w))))) alg

-- **Survey optimality**: the measure `memory` of the variant "Triangle counting" is unknown.  No lower bound is proved.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Triangle counting" is unknown.  No lower bound is proved.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end triangles

end subgraph_counting_agents

end Claims
