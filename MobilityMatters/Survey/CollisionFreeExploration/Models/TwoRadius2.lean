module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `two_radius_2` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **axes** of the variant "Two agents, anonymous graphs, vision of
radius 2" of the family `collision-free-exploration`, as the survey records
them: `direction = undirected`, `dynamics = static`, `knowledge = bound-n`,
`team = two`, `timing = sync`, `vision = radius-2`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_two_radius_2 : CFAxes where
  dynamics := .static
  direction := .undirected
  nodeIds := .anonymous
  timing := .sync
  team := .two
  coverage := .each
  knowledge := .boundN
  vision := .radius2
  help := .none
  start := .delay
  topology := .arbitrary

/-- The **model** of the variant "Two agents, anonymous graphs, vision of
radius 2" of the family `collision-free-exploration`: every agent (or the
team) visits every node and every agent stops, and no two agents are ever on
one node ([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bhagat2025Deterministic] and [Papin2026Deterministic]
and their Lean reading** (hub task 187, 18 Nov 2026).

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

Vision: the subgraph G(v, 2) with its ports and the other agent (p. 2):
`vision := .radius2`. [Papin2026Deterministic] p. 4 says "all nodes at
distance less than 2" (radius 1), but its priority rule (Def. 4.1, p. 6) needs
the other robot at distance 2 and radius 1 is impossible
([Bhagat2025Deterministic] §4; `twoRadius1_question` ), so radius 2 is the
only consistent reading. The view holds the entry port (`View.entry`, engine
finding E3 of hub task 187, fixed in the assembler; the ball of the previous
round also gives it).

NOT STATED: the times O(R(n) log n) ([Bhagat2025Deterministic] Theorem 3.1)
and 6R(N) + O(1) ([Papin2026Deterministic] Theorem 9.1) are in the known bound
N and the single-agent exploration time R, which the model does not measure;
the result rows keep only the existence of an algorithm.
[Papin2026Deterministic] §3 (pp. 4-5) reports that the stopping procedure of
[Bhagat2025Deterministic] can collide; the rows are implied by Papin's Theorem
9.1. The two open questions are NOT STATED (`OPEN_NOT_STATED` of
`scripts/formalize.py` ). -/
noncomputable def model_two_radius_2 : Model :=
  assemble axes_two_radius_2 familyGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
