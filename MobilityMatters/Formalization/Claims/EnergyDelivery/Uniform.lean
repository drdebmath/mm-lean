module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `uniform` of the family `energy-delivery`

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

section uniform
-- Variant "Arbitrary graphs, equal budgets".

/-- The variant's assumptions, as the survey records them: budgets = uniform, direction = undirected, dynamics = static. -/
def assumptions_uniform : Assumptions :=
  [("budgets", "uniform"), ("direction", "undirected"), ("dynamics", "static")]

/-- **Survey result [Chalopin2013Data]** (role "best"), on the variant "Arbitrary graphs, equal budgets", under the assumptions budgets = uniform, direction = undirected, dynamics = static: - agents, memory -, time -.  Introductory and current best (Theorem 4). The planner tries every agent as the one that fetches the message, moves it to $v_s$, and computes the smallest budget $B'$ for which the reaches (the points within distance $B'$ of the start nodes, $B'$ minus the distance walked for the moved agent) form a chain from $v_s$ to $v_t$. The smallest budget that admits a schedule is at least $B'$, and letting each agent of the chain walk to the start node of the next costs at most $2B'$. The same idea gives budget factor 2 for the decision task. -/
def obligation_Chalopin2013Data_uniform_0 (M : Model) (hassumptions : M.assumptions = assumptions_uniform) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Chalopin2013Data]** on the measure `time`: at least \\text{NP-hard}.  Bottleneck: combinatorial hardness.  
-- The precondition: strongly NP-complete (Theorem 1), by a reduction from 3-partition.
-- The precondition: holds even on unweighted graphs: each agent's start node gets a pendant path of length $B - B_i$, and the agent starts at its end.
-- The bound \\text{NP-hard} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `budget` of the variant "Arbitrary graphs, equal budgets" is unknown.  No inapproximability bound above 1 is known [Chalopin2021Collaborative].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Arbitrary graphs, equal budgets" is unknown.  Strongly NP-hard, even on unweighted graphs (Theorem 1 of [Chalopin2013Data]) and on planar graphs (Theorem 5 of [Bartschi2020Collaborative]).
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there a constant $c > 1$ such that the smallest equal budget cannot be approximated within $c$ in polynomial time unless P = NP? [Chalopin2021Collaborative] notes that no lower bound is known.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end uniform

end energy_delivery

end Claims
