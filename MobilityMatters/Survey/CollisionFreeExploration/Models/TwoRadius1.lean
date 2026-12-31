module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `two_radius_1` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **axes** of the variant "Two agents, anonymous graphs, vision of
radius 1" of the family `collision-free-exploration`, as the survey records
them: `direction = undirected`, `dynamics = static`, `knowledge = bound-n`,
`team = two`, `timing = sync`, `vision = radius-1`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_two_radius_1 : CFAxes where
  dynamics := .static
  direction := .undirected
  nodeIds := .anonymous
  timing := .sync
  team := .two
  coverage := .each
  knowledge := .boundN
  vision := .radius1
  help := .none
  start := .delay
  topology := .arbitrary

/-- The **model** of the variant "Two agents, anonymous graphs, vision of
radius 1" of the family `collision-free-exploration`: every agent (or the
team) visits every node and every agent stops, and no two agents are ever on
one node ([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bhagat2025Deterministic] and their Lean reading** (hub
task 187, 18 Nov 2026).

Graph: "Nodes are unlabeled, and all ports at any node of degree d are
arbitrarily numbered 0, ..., d-1" ([Bhagat2025Deterministic] p. 2):
`nodeIds := .anonymous`, `topology := .arbitrary`. Two-node graphs are
excluded (p. 2: "in the two-node graph, collision-free exploration is
impossible"): `team := .two` admits n ≥ 3.

Agents: two identical agents at distinct nodes, woken by the adversary (p. 2):
`team := .two`, `start := .delay`. Knowledge: "they know an upper bound n on
its size" (p. 2; [Papin2026Deterministic] p. 4: "an upper bound N on the
number of nodes"): `knowledge := .boundN` (match; engine finding E2 does not
apply). "Agents ... cannot mark the visited nodes. They cannot send any
messages" (p. 2): `help := .none`.

Goal: each agent visits every node and stops, and the agents never meet (p.
2): `coverage := .each`, read through `Solves` = NoCollision ∧ Covers ∧
AllStop. Time: "the number of rounds since the wakeup of the later agent to
the termination by both agents" (p. 2): `SettledBy` counts from `lastWake`.

Vision: "the subgraph G(v, r) induced by all nodes at distance at most r ...
all port numbers ... the other agent" (p. 2) with r = 1: `vision := .radius1`.
The ball also gives the full degrees of its nodes, which is more than the
source grants, so an impossibility proved over this model is at least as
strong as the source's. The view holds the entry port (`View.entry`, engine
finding E3 of hub task 187, fixed in the assembler; the ball of the previous
round also gives it).

Row reading: "impossible in any tree of diameter 2" (§1.1, p. 2; §4, pp.
15-16) is stated on one star with three leaves (`twoRadius1_question`); the
argument works on every star with at least two leaves. -/
noncomputable def model_two_radius_1 : Model :=
  assemble axes_two_radius_1 familyGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
