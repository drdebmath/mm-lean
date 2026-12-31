module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `path` of the family `energy-delivery`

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

section path
-- Variant "Paths".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph = path. -/
def assumptions_path : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph", "path")]

/-- **Survey result [Chalopin2014Line]** (role "best"), on the variant "Paths", under the assumptions direction = undirected, dynamics = static, graph = path: - agents, memory -, time O\\big(\\mathrm{dist}(v_s,v_t)^2\\, k^{1+4\\log \\mathrm{dist}(v_s,v_t)}\\big).  Conditions the survey records for this result: integer positions and budgets.  Introductory and current best (Theorem 1): a dynamic program over normalised schedules; the paper also states the bound $O(\\mathrm{dist}(v_s,v_t)^2\\, k^{1+4\\log(B_{\\max}+1)})$, with $B_{\\max}$ the largest budget (their $n$ is $k$ here, and their $\\Delta$ is $\\mathrm{dist}(v_s,v_t)$). -/
-- The bound(s) time O\big(\mathrm{dist}(v_s,v_t)^2\, k^{1+4\log \mathrm{dist}(v_s,v_t)}\big) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Chalopin2014Line_path_0 (M : Model) (hassumptions : M.assumptions = assumptions_path) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Chalopin2014Line]** on the measure `time`: at least \\text{weakly NP-hard}.  Bottleneck: combinatorial hardness.  
-- The precondition: NP-complete even when all positions and budgets are integers (Theorem 3), by a reduction from a weighted variant of 4-partition (Theorem 2).
-- The precondition: budgets differ: with equal budgets a path is easy [Anaya2014Convergecast].
-- The bound \\text{weakly NP-hard} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `budget` of the variant "Paths" is unknown.  The factor $\\min\\{3,\\ 1+\\max_{i,j}B_i/B_j\\}$ of arbitrary graphs applies, as [Chalopin2013Data] notes; no lower bound is known, and finding better planners is open [Chalopin2014Line].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Paths" is gap.  Weakly NP-hard against a quasi-pseudo-polynomial algorithm; whether a pseudo-polynomial algorithm exists is open [Chalopin2014Line].
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there a pseudo-polynomial algorithm for delivery on a path? Posed in [Chalopin2014Line].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Find good resource-augmented planners for delivery on a path. Posed in [Chalopin2014Line].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end path

end energy_delivery

end Claims
