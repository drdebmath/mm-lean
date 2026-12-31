module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `butterflies` of the family `subgraph-counting-agents`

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

section butterflies
-- Variant "Butterfly counting in bipartite graphs".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, timing = sync, topology = bipartite. -/
def assumptions_butterflies : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync"), ("topology", "bipartite")]

/-- **Survey result [Chand2025Butterfly]** (role "best"), on the variant "Butterfly counting in bipartite graphs", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, timing = sync, topology = bipartite: - agents, memory O(\\Delta\\log L), time O(n\\log L + \\Delta).  Conditions the survey records for this result: knows $L$, an upper bound on the identifiers.  Introductory and current best. Leader election, a spanning tree and the two sides of the bipartition take $O(n\\log L)$ rounds with $O(\\log L)$ bits (Theorem 3.5), on any graph; per-node butterfly counts then take $O(\\Delta)$ rounds and the total $O(\\Delta + \\min\\{|V_1|,|V_2|\\})$ (Theorem 4.4), with $O(\\Delta\\log L)$ bits (Lemma 4.3). -/
-- Reviewed rewriting of the survey's memory (`VALUE_REWRITE`): `O(\\Delta\\log L)` is read as
-- `O(\\Delta\\log n)`: [Chand2025Butterfly] §2.1 p. 2, IDs in [0, n^O(1)], so log λ =
-- O(log n) (label space `.powTeam 2`, only c = 2 formalised; hub task 318).
-- Reviewed rewriting of the survey's time (`VALUE_REWRITE`): `O(n\\log L + \\Delta)` is read as
-- `O(n\\log n + \\Delta)`: [Chand2025Butterfly] §2.1 p. 2, IDs in [0, n^O(1)], so log λ =
-- O(log n) (label space `.powTeam 2`, only c = 2 formalised; hub task 318).
-- The precondition k = n of the source is an instance predicate.
def obligation_Chand2025Butterfly_butterflies_0 (M : Model) (hassumptions : M.assumptions = assumptions_butterflies) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => (M.degree w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => ((M.size w * Nat.log2 (M.size w)) + M.degree w))) alg

-- **Survey optimality**: the measure `memory` of the variant "Butterfly counting in bipartite graphs" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Butterfly counting in bipartite graphs" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end butterflies

end subgraph_counting_agents

end Claims
