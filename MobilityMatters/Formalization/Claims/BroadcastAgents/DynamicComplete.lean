module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_complete` of the family `broadcast-agents`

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

section dynamic_complete
-- Variant "Dynamic complete graphs".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = complete. -/
def assumptions_dynamic_complete : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "1-interval"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync"), ("topology", "complete")]

/-- **Survey result [Das2026Broadcast]** (role "best"), on the variant "Dynamic complete graphs", under the assumptions communication = local, direction = undirected, dynamics = 1-interval, ids = unique, initial = dispersed, timing = sync, topology = complete: n-1 agents, memory -, time -.  Theorem 6.1 (upper bound from Observation 3.4). Introductory and current best. -/
def obligation_Das2026Broadcast_dynamic_complete_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_complete) : Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 1))) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Das2026Broadcast]** on the measure `agents`: at least n-1.  Bottleneck: adversarial edge changes.  Theorem 6.1 with Lemma 6.1. -/
-- The precondition: with at most $n - 2$ agents two nodes are empty.
-- The precondition: the adversary keeps open a spanning tree with every ignorant agent at least three edges from every source agent.
def obligation_lb_Das2026Broadcast_dynamic_complete_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_complete) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, M.teamAt alg w < ((M.size w - 1)) → ¬ M.Solves alg w

/-- **Survey optimality**: the measure `agents` of the variant "Dynamic complete graphs" is tight.  Exactly $n - 1$. -/
-- The survey records the exact team `n - 1`, a quantity of the instance, so the scalar
-- `AgentComplexityIs` does not apply.  Both halves are [Das2026Broadcast], Theorem 6.1,
-- p. 18 (on `K_n`, broadcast is solved iff `k ≥ n - 2` ignorant agents, that is `n - 1`
-- agents with the source): the upper bound from Observation 3.4, p. 8 (one program for
-- every team of at least `n - 1` agents), and the lower bound with Lemma 6.1, p. 18
-- (the adversary keeps every ignorant agent at distance at least three from the
-- source), as the lower-bound row of the variant states it.
-- The statement is the conjunction of: `obligation_Das2026Broadcast_dynamic_complete_0`, `obligation_lb_Das2026Broadcast_dynamic_complete_0`.
def obligation_optimal_agents_dynamic_complete (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_complete) : Prop :=
  ClaimT M (Bound.atLeast (fun w => (M.size w - 1))) (Bound.finite) (Bound.finite) (Bound.finite) ∧ ∀ alg : M.Algo, ∀ w : M.World, M.teamAt alg w < ((M.size w - 1)) → ¬ M.Solves alg w

-- **Survey optimality**: the measure `time` of the variant "Dynamic complete graphs" is unknown.  No time bound is stated.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end dynamic_complete

end broadcast_agents

end Claims
