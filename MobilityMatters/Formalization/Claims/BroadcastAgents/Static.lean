module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `static` of the family `broadcast-agents`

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

section static
-- Variant "Static graph".

/-- The variant's assumptions, as the survey records them: communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, timing = sync. -/
def assumptions_static : Assumptions :=
  [("communication", "local"), ("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("initial", "dispersed"), ("timing", "sync")]

/-- **Survey result [Das2026Broadcast]** (role "best"), on the variant "Static graph", under the assumptions communication = local, direction = undirected, dynamics = static, ids = unique, initial = dispersed, timing = sync: 2 agents, memory -, time O(D).  Observation 3.1: every agent walks towards the source agent. Introductory and current best. -/
def obligation_Das2026Broadcast_static_0 (M : Model) (hassumptions : M.assumptions = assumptions_static) : Prop :=
  ClaimT M (Bound.exact 2) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.diameter w))

/-- **Survey lower bound [Moses2026Broadcasting]** on the measure `time`: at least \\lceil D/2 \\rceil.  Bottleneck: distance.  Lemma 22 and Theorem 23 (stated for the dynamic game; the argument uses only the placement). -/
-- The precondition: the adversary places the source agent and an ignorant agent at distance $D$.
-- The precondition: two agents close their distance by at most two per round.
-- Reviewed (6 Nov 2026): the bound `⌈D/2⌉` is the worst case over the starts
-- of a graph of diameter `D` (the adversary places the source and an ignorant
-- agent `D` apart), so it is stated on admitted instances of **every** large
-- diameter (the growth clause `N ≤ D`; without it an instance of diameter 1
-- would meet it), with the ceiling `(D + 1) / 2` and an unbounded time counting
-- as large; every program of the input-team model that solves the admitted
-- instances is bound by it.
def obligation_lb_Moses2026Broadcasting_static_0 (M : Model) (hassumptions : M.assumptions = assumptions_static) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) → ∀ N : ℕ, ∃ w : M.World, M.admits alg w ∧ N ≤ M.diameter w ∧ (¬ M.timeBounded alg w ∨ (M.diameter w + 1) / 2 ≤ M.time alg w)

/-- **Survey optimality**: the measure `agents` of the variant "Static graph" is tight.  Two agents, the least possible. -/
def obligation_optimal_agents_static (M : Model) (hassumptions : M.assumptions = assumptions_static) : Prop :=
  AgentComplexityIsT M 2

/-- **Survey optimality**: the measure `time` of the variant "Static graph" is tight.  $\\Theta(D)$ rounds. -/
-- Reviewed (6 Nov 2026): the upper half is the best result (`O(D)`, two
-- agents); the lower half is `⌈D/2⌉` of [Moses2026Broadcasting] on admitted
-- instances of every large diameter, as `obligation_lb_Moses2026Broadcasting_static_0`.
def obligation_optimal_time_static (M : Model) (hassumptions : M.assumptions = assumptions_static) : Prop :=
  ClaimT M (Bound.exact 2) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.diameter w)) ∧ ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) → ∀ N : ℕ, ∃ w : M.World, M.admits alg w ∧ N ≤ M.diameter w ∧ (¬ M.timeBounded alg w ∨ (M.diameter w + 1) / 2 ≤ M.time alg w)

end static

end broadcast_agents

end Claims
