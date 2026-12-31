module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `memoryless_pebbles` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section memoryless_pebbles
-- Variant "Memoryless automaton with pebbles".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, markers = pebbles, termination = perpetual. -/
def assumptions_memoryless_pebbles : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("markers", "pebbles"), ("termination", "perpetual")]

-- **Survey result [Pattanayak2024Memoryless]** (role "best"), on the variant "Memoryless automaton with pebbles", under the assumptions direction = undirected, dynamics = static, markers = pebbles, termination = perpetual: - agents, memory 0\\ \\text{bits},\\ 2\\ \\text{pebbles}, time -.  Conditions the survey records for this result: $n$ and $\\Delta$ unknown.  Introductory and current best. If $n$ is known and the automaton starts at a node with a pebble, one pebble suffices.
-- Not stated (hub task 235, ruling of 20 Nov 2026): the variant has no model.  The graph-agent
-- engine has no pebble (scripts/generate_models.py l. 203-204, ("markers", "pebbles"): "the
-- view has no slot for a marker").  Nor does the source state the row: [Pattanayak2024Memoryless]
-- studies a single-state automaton with identical pebbles chosen for ONE rooted graph and port
-- numbering (Section 1.3 p. 151: "for any port numbering of G, there exists a DMA using α pebbles
-- that explores this graph starting at the root v"); its finite-graph results are Thm 3.1 p. 153
-- (one DMA explores all finite trees without pebbles) and Thm 3.2 p. 153 (a finite graph of
-- maximum degree 3 that no DMA explores without pebbles).  It has no "2 pebbles suffice" and no
-- "one pebble suffices if n is known"; and the uniform reading is false ([Disser2019Pebbles]
-- p. 1: for a single agent with constant memory Θ(log log n) pebbles are necessary and
-- sufficient).  The survey row is in the coordinator's survey-data batch.

-- **Survey lower bound [Pattanayak2024Memoryless]** on the measure `memory`: at least 2\\ \\text{pebbles}.  Bottleneck: trap graphs.  
-- The precondition: one pebble is insufficient in general, even if $n$ is known.
-- The precondition: a memoryless automaton without pebbles cannot explore all graphs.
-- The bound 2\\ \\text{pebbles} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Memoryless automaton with pebbles" is tight.  Two pebbles are necessary and sufficient.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Survey optimality**: the measure `time` of the variant "Memoryless automaton with pebbles" is unknown.  Time not studied.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end memoryless_pebbles

end exploration

end Claims
