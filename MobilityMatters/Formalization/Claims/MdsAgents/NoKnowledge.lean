module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `no_knowledge` of the family `mds-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MdsAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace mds_agents
-- The survey's problem `mds-agents`: Minimal dominating set by agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section no_knowledge
-- Variant "No knowledge".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync. -/
def assumptions_no_knowledge : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Chand2023Cover]** (role "introductory"), on the variant "No knowledge", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync: - agents, memory O(\\log n), time O(m).  Conditions the survey records for this result: rooted start. -/
-- The precondition k = n of the source is an instance predicate.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_no_knowledge`): [Chand2023Cover] Theorem 1, PDF p. 11, "be placed at a single node, known as the rooted initial configuration".
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Chand2023Cover_no_knowledge_0 (M : Model) (hassumptions : M.assumptions = assumptions_no_knowledge) (instances : M.World → Prop) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w ∧ instances w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.edges w)) alg

/-- **Survey result [Chand2026MDS]** (role "best"), on the variant "No knowledge", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, timing = sync: - agents, memory O(\\log n), time O(n). -/
-- The precondition k = n of the source is an instance predicate.
def obligation_Chand2026MDS_no_knowledge_1 (M : Model) (hassumptions : M.assumptions = assumptions_no_knowledge) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ, MeetsOn M (fun w => Covers M Bound.finite C alg w ∧ M.team w = M.size w) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.size w)) alg

-- **Survey optimality**: the measure `memory` of the variant "No knowledge" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "No knowledge" is unknown.  No lower bound stated.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end no_knowledge

end mds_agents

end Claims
