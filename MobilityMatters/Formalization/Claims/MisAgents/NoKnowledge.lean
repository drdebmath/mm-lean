module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `no_knowledge` of the family `mis-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MisAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mis_agents
-- The survey's problem `mis-agents`: Maximal independent set by agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section no_knowledge
-- Variant "No knowledge".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync. -/
def assumptions_no_knowledge : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Kshemkalyani2024AgentLE]** (role "introductory"), on the variant "No knowledge", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync: - agents, memory O(n\\log n), time O(n\\Delta). -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Kshemkalyani2024AgentLE_no_knowledge_0 (M : Model) (hassumptions : M.assumptions = assumptions_no_knowledge) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w)))) (Bound.bigO (fun w => (M.size w * M.degree w))) alg

/-- **Survey result [Kaur2026MIS]** (role "best"), on the variant "No knowledge", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync: - agents, memory O(\\log n), time O(\\max\\{n\\log^2 n,m\\}). -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Kaur2026MIS_no_knowledge_1 (M : Model) (hassumptions : M.assumptions = assumptions_no_knowledge) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (max ((M.size w * (Nat.log2 (M.size w) ^ 2))) (M.edges w)))) alg

-- **Survey optimality**: the measure `memory` of the variant "No knowledge" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "No knowledge" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end no_knowledge

end mis_agents

end Claims
