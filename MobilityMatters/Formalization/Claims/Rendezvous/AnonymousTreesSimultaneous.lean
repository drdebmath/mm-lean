module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `anonymous_trees_simultaneous` of the family `rendezvous`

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

section anonymous_trees_simultaneous
-- Variant "Anonymous agents in trees, simultaneous start".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite, start = simultaneous, timing = sync, topology = tree. -/
def assumptions_anonymous_trees_simultaneous : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite"), ("start", "simultaneous"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Fraigniaud2013Delays]** (role "best"), on the variant "Anonymous agents in trees, simultaneous start", under the assumptions direction = undirected, dynamics = static, graph-size = finite, start = simultaneous, timing = sync, topology = tree: - agents, memory O(\\log \\nu+\\log\\log n), time -.  Introductory and current best. With arbitrary delay, $\\Omega(\\log n)$ even on lines. -/
-- The bound(s) memory O(\log \nu+\log\log n) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0 (M : Model) (hassumptions : M.assumptions = assumptions_anonymous_trees_simultaneous) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Fraigniaud2013Delays]** on the measure `memory`: at least \\Omega(\\log \\nu+\\log\\log n).  Bottleneck: symmetry breaking.  
-- The precondition: trees of maximum degree 3.
-- The precondition: $\\nu$ = number of leaves.
-- The bound \\Omega(\\log \\nu+\\log\\log n) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Anonymous agents in trees, simultaneous start" is tight.  Matching bounds.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Survey optimality**: the measure `time` of the variant "Anonymous agents in trees, simultaneous start" is unknown.  Not the focus.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end anonymous_trees_simultaneous

end rendezvous

end Claims
