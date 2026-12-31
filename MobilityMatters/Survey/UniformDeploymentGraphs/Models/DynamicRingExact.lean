module

public import MobilityMatters.Assemble.UniformDeployment
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.UniformDeploymentGraphs.Models.Common

@[expose] public section

/-!
# The model of the variant `dynamic_ring_exact` of the family `uniform-deployment-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.UniformDeployment

/-- The **axes** of the variant "Dynamic rings, all agents" of the family
`uniform-deployment-graphs`, as the survey records them:
`direction = undirected`, `dynamics = 1-interval`, `faults = none`,
`goal = exact`, `initial = dispersed`, `timing = sync`, `topology = ring`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_dynamic_ring_exact : UDAxes where
  direction := .undirected
  dynamics := .oneInterval
  faults := .none
  goal := .exact
  initial := .dispersed
  timing := .sync
  topology := .ring

/-- The **model** of the variant "Dynamic rings, all agents" of the family
`uniform-deployment-graphs`: in every admissible run (synchronous rounds,
every agent active in each; the adversary removes at most one edge per round
of the 1-interval connected ring) every agent halts and the agents are on
distinct, evenly spread nodes (consecutive distances floor(n/k) or ceil(n/k),
n/k when k divides n) ([Shibata2022Almost], §2.2, Theorem 1).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Shibata2022Almost] and their Lean reading** (hub task
324, ruling of 23 Nov 2026; [Shibata2022Almost] §1.3 p. 2, §2.1 pp. 3-4).

Ring: "synchronous, bidirectional, and 1-interval connected" (§1.3 p. 2); the
adversary is omniscient and chooses the missing link after the agents decide
(§2.1 p. 3, proof of Theorem 1 p. 5): `direction := .undirected`,
`dynamics := .oneInterval`, the adversary `UAdversary` picks the missing edge
from the step and the configuration (the algorithm is deterministic, so this
is equivalent), `moveResult`.

(1) Anonymous agents running the same program: `UAlgorithm`. (2) The agents
know n or k (§2.1 p. 3): the model gives both (stronger agents); the rows of
the variant are the impossibility of Theorem 1 (p. 4), which holds for agents
that know both. (3) Chirality: one global clockwise direction. (4) Strong
multiplicity detection: `View.agents` is the number of agents on the node. (5)
No messages.

(6) Tokens: the paper's agent "can release it on the currently visited node"
(p. 4); in Lean each agent's token lies on its home from the start (engine
restriction). Both algorithms release the token at the home at once (Algorithm
1 line 2 p. 7, footnote 2 p. 4; Theorem 5 starts with the same 3n-round tour,
proof p. 15), so the upper bounds' algorithms are in the Lean class, and a
Lean algorithm is one of the paper's, so the Lean lower bounds follow from the
paper's.

(7) Dispersed start chosen by the adversary: `InstanceOk` asks an injective
start, n ≥ 3 and 1 ≤ k ≤ n. The variant's own model admits k = 1 (the paper
has k ≥ 2): harmless, the goal is trivial there. (8) Synchronous rounds:
`timing := .sync`, every agent acts in every step, a round is a step. Agents
detect whether they are blocked (p. 4): `View.blocked`. A final state is
absorbing ("never changes its state or leaves", p. 3): halted agents never
act.

Measures: time is "the number of rounds for agents to solve the problem" (p.
6), `instanceTime`; moves are the total number of edge traversals, `movesBy`
on `Model.onMoves`; memory is `bits`, ⌈log2⌉ of the number of states (of the
used states in the `assembleK` models). Goal: the almost goal (`.almost`, an
evenly spread k-set with all agents but one on distinct nodes of it) is
equivalent to Definition 1 (p. 5): removing one node of an evenly spread k-set
merges two consecutive gaps into one of 2⌊n/k⌋, ⌊n/k⌋+⌈n/k⌉ or 2⌈n/k⌉, and
conversely. The exact goal (`.exact`) is the one Theorem 1 (p. 4) shows
impossible when k divides n. -/
noncomputable def model_dynamic_ring_exact : Model :=
  assemble axes_dynamic_ring_exact familyGoal

/-- The team belongs to the instance (the assembler reads it there). -/
theorem model_dynamic_ring_exact_teamAt (u : model_dynamic_ring_exact.Algo) (w : model_dynamic_ring_exact.World) :
    model_dynamic_ring_exact.teamAt u w = model_dynamic_ring_exact.team w := rfl

end MobilityMatters.Survey.UniformDeploymentGraphs.Models
