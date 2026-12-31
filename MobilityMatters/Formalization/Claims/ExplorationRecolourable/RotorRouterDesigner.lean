module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rotor_router_designer` of the family `exploration-recolourable`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/ExplorationRecolourable.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration_recolourable
-- The survey's problem `exploration-recolourable`: Exploration of recolourable graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section rotor_router_designer
-- Variant "Rotor-router with pointers set by a designer".

/-- The variant's assumptions, as the survey records them: colouring = designer, direction = undirected, dynamics = static, memory = oblivious, ports = ports, recolouring = unrestricted, termination = perpetual, view = own. -/
def assumptions_rotor_router_designer : Assumptions :=
  [("colouring", "designer"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("ports", "ports"), ("recolouring", "unrestricted"), ("termination", "perpetual"), ("view", "own")]

/-- **Survey result [Bampas2009LockIn]** (role "best"), on the variant "Rotor-router with pointers set by a designer", under the assumptions colouring = designer, direction = undirected, dynamics = static, memory = oblivious, ports = ports, recolouring = unrestricted, termination = perpetual, view = own: - agents, \\deg(v) colours, memory 0, time O(m).  Conditions the survey records for this result: the designer knows the port numbers when it sets the pointers.  Introductory and current best (Section 2.1, cases $P$-all and $A()P(f)$): the designer chooses pointers that make the walk follow an Euler tour of the arcs from the start, so every edge is traversed in both directions, and every node visited, within $2m$ moves. The bound is on the *lock-in time*, which bounds the time to visit every node. -/
-- The bound(s) colours \deg(v) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Bampas2009LockIn_rotor_router_designer_0 (M : Model) (hassumptions : M.assumptions = assumptions_rotor_router_designer) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.bigO (fun w => M.edges w))

-- **Survey optimality**: the measure `colours` of the variant "Rotor-router with pointers set by a designer" is unknown.  $\\deg(v)$ colours per node suffice; no lower bound is known when the designer chooses the initial colours.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `memory` of the variant "Rotor-router with pointers set by a designer" is tight.  Zero bits. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_rotor_router_designer (M : Model) (hassumptions : M.assumptions = assumptions_rotor_router_designer) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.bigO (fun w => M.edges w))

-- **Survey optimality**: the measure `time` of the variant "Rotor-router with pointers set by a designer" is unknown.  Lock-in takes $\\Theta(m)$ moves here, since an Euler tour of the arcs has $2m$ of them; the time to visit every node may be smaller, and no lower bound is known for it in this setting.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How few moves does a rotor-router with designer pointers need to visit every node, as opposed to locking in? In Hamiltonian graphs the pointers can follow a Hamiltonian cycle [Bampas2009LockIn].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end rotor_router_designer

end exploration_recolourable

end Claims
