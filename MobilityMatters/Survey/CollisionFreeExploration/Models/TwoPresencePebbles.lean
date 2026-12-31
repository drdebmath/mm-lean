module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `two_presence_pebbles` of the family `collision-free-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree

/-- The **axes** of the variant "Two agents sensing presence, with coloured
pebbles" of the family `collision-free-exploration`, as the survey records
them: `coverage = team`, `direction = undirected`, `dynamics = static`,
`help = pebbles`, `knowledge = exact-n`, `team = two`, `timing = sync`,
`vision = presence`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_two_presence_pebbles : CFAxes where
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
  topology := .arbitrary

/-- The **model** of the variant "Two agents sensing presence, with coloured
pebbles" of the family `collision-free-exploration`: every agent (or the team)
visits every node and every agent stops, and no two agents are ever on one
node ([Czyzowicz2017Collisionfree], [Bhagat2025Deterministic]).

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

Help: "A pebble placement algorithm is a function L : I → {C ∪ {0}}^|V|, where
I is an instance of type (G, v1, v2)", "either 0 or 1 pebble" on every node,
seen by an agent "only when it visits v" (§1.2, p. 3): `help := .pebbles`, the
oracle puts one colour `≤ colours` (`0`: none) on every node and an agent sees
the pebble of its own node only. The oracle reads the graph, the team and the
start nodes, not the wake-up rounds nor the bound (`pebbles` passes
`wake := 0` and `bound := n`; finding E1 of hub task 186: an oracle that sees
the schedule solves the class of Theorem 2.1 with one colour). `colours` is
the colour index `|C|` (p. 3).

Rows: the result (Theorem 2.2, p. 28: three colours) is about correctness; its
time `O(Δ^D)` is a remark with no proof in the source (§2.3, p. 29). The
colour lower bound (Lemmas 2.1, 2.2, Theorem 2.1, pp. 6-7) holds in this model
with the oracle blind to the schedule (E1). The colour optimality is a gap, 2
or 3. The open question on the time with three colours is not stated (no
target bound, Conclusion, p. 32; reviewed table `OPEN_NOT_STATED` of
`scripts/formalize.py` ). -/
noncomputable def model_two_presence_pebbles : Model :=
  assemble axes_two_presence_pebbles familyGoal

end MobilityMatters.Survey.CollisionFreeExploration.Models
