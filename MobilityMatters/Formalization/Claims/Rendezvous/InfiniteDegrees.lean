module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `infinite_degrees` of the family `rendezvous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Rendezvous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace rendezvous
-- The survey's problem `rendezvous`: Rendezvous
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section infinite_degrees
-- Variant "Labelled agents, graphs with infinite degrees".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, ids = unique, timing = sync. -/
def assumptions_infinite_degrees : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Pattanayak2024Treasure]** (role "best"), on the variant "Labelled agents, graphs with infinite degrees", under the assumptions direction = undirected, dynamics = static, ids = unique, timing = sync: - agents, memory -, time O((W\\log L)^3).  Introductory and current best (Theorem 3.1). -/
-- The bound(s) time O((W\log L)^3) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
-- In this variant the bounds in the labels and the initial distance are not
-- stated (reviewed table `RENDEZVOUS_LABEL_NOT_STATED`): the bound is in the weight `W` of a path, which the model does not have.
def obligation_Pattanayak2024Treasure_infinite_degrees_0 (M : Model) (hassumptions : M.assumptions = assumptions_infinite_degrees) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Pattanayak2024Treasure]** on the measure `time`: at least \\Omega(\\max(W,\\log L)).  Bottleneck: port addressing.  
-- The precondition: $W=\\max(w(v_1,v_2),w(v_2,v_1))$, the path weight of the treasure-hunt variant.
-- The precondition: e.g. the infinite tree with all degrees infinite.
-- The bound \\Omega(\\max(W,\\log L)) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.
-- In this variant the bounds in the labels and the initial distance are not
-- stated (reviewed table `RENDEZVOUS_LABEL_NOT_STATED`): the bound is in the weight `W` of a path, which the model does not have.

-- **Survey optimality**: the measure `memory` of the variant "Labelled agents, graphs with infinite degrees" is unknown.  Memory is unbounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Labelled agents, graphs with infinite degrees" is gap.  Cubic.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Find an optimal rendezvous algorithm, \"even for finite graphs\" [Pattanayak2024Treasure].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end infinite_degrees

end rendezvous

end Claims
