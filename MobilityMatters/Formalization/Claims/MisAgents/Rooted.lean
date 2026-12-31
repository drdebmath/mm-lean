module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rooted` of the family `mis-agents`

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

section rooted
-- Variant "Rooted start, no knowledge".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, initial = rooted, timing = sync. -/
def assumptions_rooted : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("initial", "rooted"), ("timing", "sync")]

/-- **Survey result [Pattanayak2024MIS]** (role "best"), on the variant "Rooted start, no knowledge", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, initial = rooted, timing = sync: - agents, memory O(\\log n), time O(n\\Delta).  Introductory and current best (Theorem 3.1, Algorithm MIS-GraphRooted): a depth-first traversal that settles one agent on each new node, while the unsettled agents visit the neighbours of that node to learn whether one of them is already in the set; at most $4m$ rounds of traversal and $2\\delta$ rounds of visits at a node of degree $\\delta$. No knowledge of graph parameters. On trees, $O(D^2)$ rounds with $O(\\log n)$ bits (Theorem 4.2). -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Pattanayak2024MIS_rooted_0 (M : Model) (hassumptions : M.assumptions = assumptions_rooted) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.size w * M.degree w))) alg

-- **Survey optimality**: the measure `memory` of the variant "Rooted start, no knowledge" is unknown.  [Pattanayak2024MIS] call $O(\\log n)$ bits optimal because an agent stores its ID; no lower bound is recorded here.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Rooted start, no knowledge" is unknown.  No lower bound. From an arbitrary start, $O(\\max\\{n\\log^2 n, m\\})$ rounds with $O(\\log n)$ bits [Kaur2026MIS] carry over and are faster when $m = o(n\\Delta)$ and $\\Delta$ exceeds $\\log^2 n$.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end rooted

end mis_agents

end Claims
