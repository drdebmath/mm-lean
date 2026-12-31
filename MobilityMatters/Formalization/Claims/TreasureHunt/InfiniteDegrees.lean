module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `infinite_degrees` of the family `treasure-hunt`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/TreasureHunt.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace treasure_hunt
-- The survey's problem `treasure-hunt`: Treasure hunt
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section infinite_degrees
-- Variant "Anonymous graphs with possibly infinite degrees".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static. -/
def assumptions_infinite_degrees : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static")]

-- **Survey result [Pattanayak2024Treasure]** (role "best"), on the variant "Anonymous graphs with possibly infinite degrees", under the assumptions direction = undirected, dynamics = static: - agents, memory -, time O(w(s,v^*)).  Introductory and current best (Theorem 2.1).
-- Not stated (hub task 320): [Pattanayak2024Treasure] §1.2 allows countably infinite
-- degrees. Theorem 2.1 (p.6) bounds the cost by O(w(s,t)), with path-type weight
-- δ·2^δ·m^δ. GraphAgentInstance has finitely many vertices and ports, and no weight
-- measure of this kind. The paper-model development is Variants/TreasureHunt/InfiniteDegrees.

-- **Survey lower bound [Pattanayak2024Treasure]** on the measure `time`: at least \\Omega(w(s,v^*)).  Bottleneck: port addressing.  
-- The precondition: among universal algorithms (no knowledge of the graph).
-- The precondition: graphs whose nodes may have countably infinite degree.
-- The bound \\Omega(w(s,v^*)) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Anonymous graphs with possibly infinite degrees" is tight.  No help is used.
-- Not stated (hub task 320): the survey records absence of help. Bound.exact 0 on M.bits
-- would constrain program memory (control states and register), which both sources permit.

-- **Survey optimality**: the measure `time` of the variant "Anonymous graphs with possibly infinite degrees" is tight.  Optimal order of magnitude among universal algorithms.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

end infinite_degrees

end treasure_hunt

end Claims
