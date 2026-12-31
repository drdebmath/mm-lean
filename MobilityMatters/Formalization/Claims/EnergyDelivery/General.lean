module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `general` of the family `energy-delivery`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/EnergyDelivery.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace energy_delivery
-- The survey's problem `energy-delivery`: Delivery by energy-constrained agents
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section general
-- Variant "Arbitrary graphs".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static. -/
def assumptions_general : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static")]

/-- **Survey result [Chalopin2013Data]** (role "best"), on the variant "Arbitrary graphs", under the assumptions direction = undirected, dynamics = static: - agents, memory -, time -.  Introductory and current best (Corollary 1). Call the points within distance $B_i$ of agent $i$'s start node its reach. If no chain of agents with overlapping reaches joins $v_s$ to $v_t$, no schedule exists; otherwise each agent of the chain fetches the message in the reach of the previous one, returns to its start node and carries the message into the reach of the next one, which costs at most $3B_i$ (Theorem 3). The factor $1+\\max_{i,j}B_i/B_j$ comes from the 2-approximation for equal budgets. Their $R_i$ is $B_i$ here, and their $\\Delta$ is $\\max_{i,j}B_i/B_j$. -/
def obligation_Chalopin2013Data_general_0 (M : Model) (hassumptions : M.assumptions = assumptions_general) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Bartschi2020Collaborative]** (role "best"), on the variant "Arbitrary graphs", under the assumptions direction = undirected, dynamics = static: - agents, memory -, time \\text{poly}(n, m).  Conditions the survey records for this result: $k$ constant (Corollary 1).  Theorem 7: if the order in which the agents carry the message is fixed, the planner computes, agent by agent, the points where the message can be, in $O(k(n+m)(n\\log n + m))$ time; trying every order gives Corollary 1. [Chalopin2013Data] had shown this when agents hand the message over only at nodes (Theorem 2). The hardness thus lies in choosing the order. -/
-- The survey writes the time as a polynomial of unstated degree (or a soft-O,
-- `\\text{poly}(n, m)`), so the bound has an existential exponent `p`: the time is
-- `O((M.size + M.edges + 1) ^ p)` for one `p`.
def obligation_Bartschi2020Collaborative_general_1 (M : Model) (hassumptions : M.assumptions = assumptions_general) : Prop :=
  ∃ p : ℕ, ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w + M.edges w + 1) ^ p))

-- **Survey lower bound [Chalopin2013Data]** on the measure `time`: at least \\text{NP-hard}.  Bottleneck: combinatorial hardness.  
-- The precondition: strongly NP-complete (Theorem 1), by a reduction from 3-partition with polynomially bounded numbers.
-- The precondition: holds even on unweighted graphs and with equal budgets.
-- The bound \\text{NP-hard} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey lower bound [Bartschi2020Collaborative]** on the measure `budget`: at least 3.  Bottleneck: combinatorial hardness.  
-- The precondition: no polynomial-time planner with factor $3 - \\varepsilon$, for any $\\varepsilon > 0$, unless P = NP (Theorem 6), by a reduction from 3SAT built on the planar construction.
-- The measure `budget` is not one of the model's measures, so no proposition
-- is stated for it; the survey's own bound is in the text above.

-- **Survey optimality**: the measure `budget` of the variant "Arbitrary graphs" is tight.  Factor 3 against $3-\\varepsilon$ (unless P = NP).
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Survey optimality**: the measure `time` of the variant "Arbitrary graphs" is unknown.  Strongly NP-hard; exact planners are known to run in polynomial time only for a constant number of agents.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: What is the complexity of delivering several messages at once, for instance on paths? Raised in [Bartschi2020Collaborative].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end general

end energy_delivery

end Claims
