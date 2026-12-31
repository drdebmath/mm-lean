module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_ring` of the family `broadcast-agents`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BroadcastAgents.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace broadcast_agents
-- The survey's problem `broadcast-agents`: Broadcast by agents in dynamic graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section dynamic_ring
-- Variant "Dynamic rings".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = ring. -/
def assumptions_dynamic_ring : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "1-interval"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync"), ("topology", "ring")]

/-- **Survey result [Das2026Broadcast]** (role "best"), on the variant "Dynamic rings", under the assumptions communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = ring: 3 agents, memory -, time -.  Theorem 4.1: if and only if, for $n \\ge 5$; two agents suffice for $n < 5$. Introductory and current best. -/
def obligation_Das2026Broadcast_dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  ClaimT M (Bound.exact 3) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Das2026Broadcast]** on the measure `agents`: at least 3.  Bottleneck: adversarial edge changes.  Theorem 4.1. -/
-- The precondition: a ring with $n \\ge 5$ nodes.
-- The precondition: the adversary removes an edge of the shorter path between the two agents in every round.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`) is
-- the instance predicate of the bound: the rings of at least five nodes, `5 ≤ M.size w` ([Das2026Broadcast] Theorem 4.1: "a ring with n ≥ 5 nodes").
def obligation_lb_Das2026Broadcast_dynamic_ring_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  NeedsAgents M 3 Bound.finite Bound.finite Bound.finite ((fun w => 5 ≤ M.size w))

/-- **Survey optimality**: the measure `agents` of the variant "Dynamic rings" is tight.  Exactly 3 for $n \\ge 5$. -/
def obligation_optimal_agents_dynamic_ring (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_ring) : Prop :=
  AgentComplexityIsT M 3

-- **Survey optimality**: the measure `time` of the variant "Dynamic rings" is unknown.  Not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end dynamic_ring

end broadcast_agents

end Claims
