module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `graphs_global` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollaborativeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace collaborative_exploration
-- The survey's problem `collaborative-exploration`: Collaborative exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section graphs_global
-- Variant "Arbitrary graphs, complete communication".

/-- The variant's assumptions, as the survey records them: communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync. -/
def assumptions_graphs_global : Assumptions :=
  [("communication", "global"), ("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("timing", "sync")]

-- **Survey result [Cosson2023BFDN]** (role "best"), on the variant "Arbitrary graphs, complete communication", under the assumptions communication = global, connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync: - agents, memory -, time \\tfrac{2n}{k}+D^2(\\min\\{\\log\\Delta,\\log k\\}+2).  Conditions the survey records for this result: agents know their distance to the root.  Proposition 7; $n$ counts edges here.
-- Not stated (hub task 181, coordinator ruling of 19 Nov 2026, G1): the agents of
-- [Cosson2023BFDN] Prop. 7 (p.14) know their distance to the origin ("assume that the k robots
-- are aware at all times of their distance to the origin"), map-type knowledge the engine
-- lacks (GA-map; `knowledge := .none`), and the paper says "without further assumption, the
-- guarantees of BFDN do not generalize to graphs" (p.14).  Communication is global in the
-- source and in the model (the global view, hub task 362).  The shape 2n/k + D^2(min{log Δ,
-- log k} + 2), n the edges and D the radius from the origin, is faithful; restate after
-- planned 366 (a distance value).

-- **Survey optimality**: the measure `memory` of the variant "Arbitrary graphs, complete communication" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Arbitrary graphs, complete communication" is unknown.  No $o(k)$-competitive algorithm is known without extra knowledge; lower bounds are inherited from trees.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Is there an $o(k)$-competitive collaborative exploration algorithm for arbitrary graphs? (Stated as open in [Cosson2026Polylog].)
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end graphs_global

end collaborative_exploration

end Claims
