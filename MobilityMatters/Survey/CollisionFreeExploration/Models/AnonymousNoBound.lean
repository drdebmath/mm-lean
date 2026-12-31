module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `anonymous_no_bound` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **axes** of the variant "Anonymous graphs, nothing known" of the
family `collision-free-exploration`, as the survey records them:
`direction = undirected`, `dynamics = static`, `start = simultaneous`,
`team = two`, `timing = sync`, `vision = radius-2`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_anonymous_no_bound : CFAxes where
  dynamics := .static
  direction := .undirected
  nodeIds := .anonymous
  timing := .sync
  team := .two
  coverage := .each
  knowledge := .none
  vision := .radius2
  help := .none
  start := .simultaneous
  topology := .arbitrary

/-- The **model** of the variant "Anonymous graphs, nothing known" of the
family `collision-free-exploration`: every agent (or the team) visits every
node and every agent stops, and no two agents are ever on one node
([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bhagat2025Deterministic] §4 and their Lean reading**
(hub task 185, 19 Nov 2026).

Graph: "Nodes are unlabeled, and all ports at any node of degree d are
arbitrarily numbered 0, ..., d-1" (p. 2): `nodeIds := .anonymous`,
`topology := .arbitrary`; `team := .two` admits n ≥ 3.

Agents: two identical agents at distinct nodes (p. 2): `team := .two`,
"starting simultaneously" (§4, p. 15): `start := .simultaneous`. Knowledge: no
upper bound on the size (§4, p. 15: "in the absence of any upper bound on the
size of the graph"): `knowledge := .none`. No marking and no messages (p. 2):
`help := .none`.

Vision: the subgraph G(v, 2) with its ports and the other agent (p. 2):
`vision := .radius2`; it gives the entry port (engine finding E3 of hub task
187).

Goal: each agent visits every node and stops, and the agents never meet (p.
2): `coverage := .each`, read through `Solves` = NoCollision ∧ Covers ∧
AllStop (anywhere: the nodes are anonymous).

Rows: the impossibility (§4, p. 15: "impossible to perform exploration with
stop by any team of agents starting simultaneously in some ring in which all
ports are numbered 0,1,0,1,... clockwise, regardless of the radius of vision")
is stated for this variant's scope, `k = 2` agents with vision radius 2
(`QuestionT`: no algorithm solves every admitted instance); the survey's "any
number of agents and any vision radius" is wider, and the engine has no
general team size `k` with radius `r` for this goal. -/
noncomputable def model_anonymous_no_bound : Model :=
  assemble axes_anonymous_no_bound familyGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
