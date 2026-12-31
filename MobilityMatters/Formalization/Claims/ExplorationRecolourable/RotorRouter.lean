module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `rotor_router` of the family `exploration-recolourable`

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

section rotor_router
-- Variant "Rotor-router: a pointer in every node".

/-- The variant's assumptions, as the survey records them: colouring = adversarial, direction = undirected, dynamics = static, memory = oblivious, ports = ports, recolouring = unrestricted, termination = perpetual, view = own. -/
def assumptions_rotor_router : Assumptions :=
  [("colouring", "adversarial"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("ports", "ports"), ("recolouring", "unrestricted"), ("termination", "perpetual"), ("view", "own")]

/-- **Survey result [Yanovski2003Ant]** (role "best"), on the variant "Rotor-router: a pointer in every node", under the assumptions colouring = adversarial, direction = undirected, dynamics = static, memory = oblivious, ports = ports, recolouring = unrestricted, termination = perpetual, view = own: - agents, \\deg(v) colours, memory 0, time O(mD).  Introductory and current best: within $2|E|D$ moves every arc has been traversed and the walk repeats an Euler tour of the arcs (Corollary 7 and Theorem 3, with $|E| = 2m$ counting both directions of every edge), so every node is visited within $O(mD)$ moves. The paper starts every pointer at the first port of an arbitrary port order, which is the same as an arbitrary pointer; Bampas et al. restate the bound for any initial pointers and ports (their Theorem 1) [Bampas2009LockIn]. -/
-- The bound(s) colours \deg(v), time O(mD) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Yanovski2003Ant_rotor_router_0 (M : Model) (hassumptions : M.assumptions = assumptions_rotor_router) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.finite)

-- **Survey lower bound [Menc2017Rotor]** on the measure `colours`: at least \\deg(v)\\ \\text{at each node } v.  Bottleneck: port addressing.  
-- The precondition: an oblivious agent without the entry port needs $\\deg(v)$ distinct inputs at $v$ to leave by every port (Observation 1.1).
-- The bound \\deg(v)\\ \\text{at each node } v mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey lower bound [Menc2017Rotor]** on the measure `time`: at least \\Omega(n^3).  Bottleneck: unknown inport.   -/
-- The precondition: any oblivious agent without the entry port, even with unbounded node memory (Theorem 2.3).
-- The precondition: uniform initial node memory, so it holds a fortiori from arbitrary colours.
-- The precondition: on a path, $(n-1)^2$ moves are needed for a worst-case port numbering (Theorem 2.2), which the rotor-router attains.
def obligation_lb_Menc2017Rotor_rotor_router_1 (M : Model) (hassumptions : M.assumptions = assumptions_rotor_router) : Prop :=
  NeedsOmegaTime M (fun w => (M.size w ^ 3))

-- **Survey optimality**: the measure `colours` of the variant "Rotor-router: a pointer in every node" is tight.  $\\deg(v)$ colours per node, the minimum.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

/-- **Survey optimality**: the measure `memory` of the variant "Rotor-router: a pointer in every node" is tight.  Zero bits. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_optimal_memory_rotor_router (M : Model) (hassumptions : M.assumptions = assumptions_rotor_router) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.finite)

/-- **Survey optimality**: the measure `time` of the variant "Rotor-router: a pointer in every node" is tight.  Worst case over $n$-node graphs: $O(mD) = O(n^3)$ against $\\Omega(n^3)$. For a given graph the rotor-router may be slower than a cleverer rule. -/
-- Read on the admitted instances (`ThetaBoundTimeT`, defect queue item 30): the old
-- shape read its claim on every world and grew the size, not the bound.
def obligation_optimal_time_rotor_router (M : Model) (hassumptions : M.assumptions = assumptions_rotor_router) : Prop :=
  ThetaBoundTimeT M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.bigO (fun w => (M.size w ^ 3))) (fun w => (M.size w ^ 3))

-- **Open question of the survey**: For which graphs (other than paths) is the rotor-router exactly time-optimal among oblivious agents without the entry port [Menc2017Rotor]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end rotor_router

end exploration_recolourable

end Claims
