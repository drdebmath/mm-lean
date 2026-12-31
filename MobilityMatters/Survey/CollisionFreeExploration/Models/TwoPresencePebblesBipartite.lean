module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `two_presence_pebbles_bipartite` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **axes** of the variant "Two agents sensing presence, with coloured
pebbles, bipartite graphs" of the family `collision-free-exploration`, as the
survey records them: `coverage = team`, `direction = undirected`,
`dynamics = static`, `help = pebbles`, `knowledge = exact-n`, `team = two`,
`timing = sync`, `topology = bipartite`, `vision = presence`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_two_presence_pebbles_bipartite : CFAxes where
  dynamics := .static
  direction := .undirected
  nodeIds := .anonymous
  timing := .sync
  team := .two
  coverage := .team
  knowledge := .exactN
  vision := .presence
  help := .pebbles
  start := .delay
  topology := .bipartite

/-- The **model** of the variant "Two agents sensing presence, with coloured
pebbles, bipartite graphs" of the family `collision-free-exploration`: every
agent (or the team) visits every node and every agent stops, and no two agents
are ever on one node ([Czyzowicz2017Collisionfree],
[Bhagat2025Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Das2025Collisionfree] and their Lean reading** (hub task
187, 18 Nov 2026).

Graph: an anonymous port-labelled connected graph (§1.2, p. 2), bipartite for
Theorem 2.3 (§2.3, pp. 29-30): `nodeIds := .anonymous`,
`topology := .bipartite` (a proper 2-colouring). `team := .two` admits n ≥ 3;
for n = 2 both nodes are visited at the start under team coverage, so the
exclusion is harmless.

Agents: two identical agents woken by the adversary (p. 2): `team := .two`,
`start := .delay`. Vision: an agent senses the presence of the other agent at
a neighbouring node (p. 2): `vision := .presence`.

Help: an oracle places one coloured pebble per node, seen by an agent at its
own node; the colour index is the number of colours (p. 3):
`help := .pebbles`. The oracle is shown the graph, the team and the start
nodes only (`pebbles` replaces the wake-up rounds by 0 and the bound by n), as
Das's placement reads (G, x, y) (pp. 29-30) (engine finding E1 of hub task
186, fixed in the assembler; before, the oracle also saw the schedule and the
bound).

Knowledge: "if the agent knows n" (p. 29; ExploreUniversal(n) and waits of 2n,
p. 30): `knowledge := .exactN`, the agents are told n itself (`know`; engine
finding E2 of hub task 186, fixed in the assembler; before, `.boundN` admitted
every n ≤ N and the poly(n) row asked more than the source).

Entry port: "if an agent takes the edge with the port number p and reaches an
adjacent node w, then it learns the port q, through which it entered w" (§1.2,
p. 2): the view holds the port by which the agent entered its node in its last
move (`View.entry`, `none` before its first move; engine finding E3 of hub
task 187, fixed in the assembler; before, the views under `presence` had no
entry port), so the algorithm of Theorem 2.3 (it returns to the previous node,
§2.3 p. 30, and its universal exploration sequence reads the entry port) can
run in the model.

Goal: "every node is visited by at least one mobile agent" (p. 2) and both
agents terminate without ever meeting: `coverage := .team`, read through
`Solves` = NoCollision ∧ Covers ∧ AllStop. Time: the round by which both
agents have terminated (p. 2); `SettledBy` counts from `lastWake`, as the
proof of Theorem 2.3 does (p. 31), which is at most the paper's measure.

The colour optimality is a gap of 1 or 2, not tight: the class of Theorem 2.1
(p. 5, p. 7) contains a triangle, so the one-colour impossibility is not shown
on bipartite graphs (survey-data correction, ruling of 18 Nov 2026). -/
noncomputable def model_two_presence_pebbles_bipartite : Model :=
  assemble axes_two_presence_pebbles_bipartite familyGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
