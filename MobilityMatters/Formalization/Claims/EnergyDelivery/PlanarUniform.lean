module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `planar_uniform` of the family `energy-delivery`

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

section planar_uniform
-- Variant "Planar graphs, equal budgets".

/-- The variant's assumptions, as the survey records them: budgets = uniform, direction = undirected, dynamics = static, graph = planar. -/
def assumptions_planar_uniform : Assumptions :=
  [("budgets", "uniform"), ("direction", "undirected"), ("dynamics", "static"), ("graph", "planar")]

-- **Survey lower bound [Bartschi2020Collaborative]** on the measure `time`: at least \\text{NP-hard}.  Bottleneck: combinatorial hardness.  
-- The precondition: strongly NP-hard, by a reduction from planar 3SAT (Theorem 5).
-- The precondition: equal budgets: an edge of length $B - B_i$ is added at each agent's start node, and the agent moved to its end.
-- The bound \\text{NP-hard} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `budget` of the variant "Planar graphs, equal budgets" is unknown.  A factor 2 holds as on arbitrary graphs; no lower bound is known.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Planar graphs, equal budgets" is unknown.  Strongly NP-hard.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there an inapproximability bound for the smallest equal budget, already on planar graphs? No lower bound above 1 is known for any graph class [Chalopin2021Collaborative].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end planar_uniform

end energy_delivery

end Claims
