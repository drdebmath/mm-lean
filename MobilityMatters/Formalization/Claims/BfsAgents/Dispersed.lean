module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dispersed` of the family `bfs-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BfsAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace bfs_agents
-- The survey's problem `bfs-agents`: BFS tree by agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dispersed
-- Variant "Dispersed start, root unknown".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, knowledge = none, timing = sync. -/
def assumptions_dispersed : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("initial", "dispersed"), ("knowledge", "none"), ("timing", "sync")]

/-- **Survey result [Chand2025Trees]** (role "best"), on the variant "Dispersed start, root unknown", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, knowledge = none, timing = sync: - agents, memory O(\\log n), time O(\\min(D\\Delta,m\\log n)+n\\log n+\\Delta\\log^2 n).  Introductory and current best without knowledge of the root; $O(D\\Delta)$ was known with a known root. -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Chand2025Trees_dispersed_0 (M : Model) (hassumptions : M.assumptions = assumptions_dispersed) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (((min ((M.diameter w * M.degree w)) ((M.edges w * Nat.log2 (M.size w)))) + (M.size w * Nat.log2 (M.size w))) + (M.degree w * (Nat.log2 (M.size w) ^ 2))))) alg

-- **Survey optimality**: the measure `memory` of the variant "Dispersed start, root unknown" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Dispersed start, root unknown" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end dispersed

end bfs_agents

end Claims
