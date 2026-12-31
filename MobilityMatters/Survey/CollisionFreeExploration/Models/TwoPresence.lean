module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `two_presence` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **axes** of the variant "Two agents sensing presence, no pebbles" of
the family `collision-free-exploration`, as the survey records them:
`coverage = team`, `direction = undirected`, `dynamics = static`,
`knowledge = exact-n`, `team = two`, `timing = sync`, `vision = presence`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_two_presence : CFAxes where
  dynamics := .static
  direction := .undirected
  nodeIds := .anonymous
  timing := .sync
  team := .two
  coverage := .team
  knowledge := .exactN
  vision := .presence
  help := .none
  start := .delay
  topology := .arbitrary

/-- The **model** of the variant "Two agents sensing presence, no pebbles" of
the family `collision-free-exploration`: every agent (or the team) visits
every node and every agent stops, and no two agents are ever on one node
([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Das2025Collisionfree] and their Lean reading** (hub task
186, 18 Nov 2026; arXiv v1).

Graph: a connected port-labelled graph, "anonymous" (abstract, p. 1; p. 3), of
any topology the agents "do not know" (p. 2): `nodeIds := .anonymous`,
`topology := .arbitrary` (`PortsOk`, `Connected` ); the adversary chooses the
port numbers.

Knowledge: "The agents know the size of the graph" (§1.2, p. 2):
`knowledge := .exactN`, the agents are told `n` itself (`know`; the instance's
bound is not read; finding E2 of hub task 186; until 18 Nov 2026 they were
told a bound `N ≥ n` ).

Agents: two identical deterministic agents with unbounded memory (§1.2, p. 2):
`team := .two` (`k = 2`); the model's `3 ≤ n` comes from
[Bhagat2025Deterministic] and excludes only the path of two nodes. A moving
agent learns the port by which it enters its node (`entry`, finding E3 of hub
task 187).

Vision: an agent can "detect the presence" of the other agent on a
neighbouring node "but ha[s] no idea at which neighboring node" (§1.2, p. 2):
`vision := .presence` (a sleeping agent is sensed too, which the algorithm of
§2.2 uses).

Start: the agents "may wake up in different rounds", chosen by the adversary
(§1.2, p. 2): `start := .delay`.

Goal: every node is visited by some agent, no two agents are ever on one node,
and both agents terminate (§1.2, p. 2): `coverage := .team`, `NoCollision`,
`AllStop` (anywhere: the nodes are anonymous). Time: "the minimum local round
number by which both agents have terminated" (p. 2); the model counts the
rounds from the later wake-up to the last move (`SettledBy`), at most that,
and the difference does not change an `O(·)` bound.

Help: no pebble (`help := .none`, `colours = 0` ).

Rows: the impossibility (§1.2, p. 3: "not possible even for a line of length
2", "even if the agents wake up at the same time") is stated for the
simultaneous starts (the lower bound and the time optimality, reviewed table
`INSTANCE_CLASS` of `scripts/formalize.py`: `∀ i, w.1.wake i = 0` ); the
colour optimality over every instance. -/
noncomputable def model_two_presence : Model :=
  assemble axes_two_presence familyGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
