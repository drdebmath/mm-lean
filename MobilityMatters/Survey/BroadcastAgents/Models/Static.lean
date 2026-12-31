module

public import MobilityMatters.Assemble.BroadcastAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BroadcastAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `static` of the family `broadcast-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BroadcastAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents

/-- The **axes** of the variant "Static graph" of the family
`broadcast-agents`, as the survey records them: `communication = local`,
`direction = undirected`, `dynamics = static`, `ids = unique`,
`initial = dispersed`, `timing = sync`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_static : BroadcastAxes where
  communication := .local_
  direction := .undirected
  dynamics := .static
  ids := .unique
  initial := .dispersed
  timing := .sync
  topology := .arbitrary

/-- The **model** of the variant "Static graph" of the family
`broadcast-agents`: against every admissible adversary (a connected spanning
subgraph of the graph in every round, the graph itself when it is static),
some round has every agent holding the message ([Das2026Broadcast], §2).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Das2026Broadcast] and [Moses2026Broadcasting] and their
Lean reading** (hub task 177, 19 Nov 2026; audit of the variant `static`,
contract approved 18 Nov 2026).

Graph class: an arbitrary connected graph G = (V, E) with n nodes, always the
whole graph. "In a static graph G, broadcast can be solved for any k ≥ 1"
(Observation 3.1, PDF p. 7): `topology := .arbitrary`, `dynamics := .static`,
and `AdvOk` forces `adv s = G` in every round.

Graph: "The network topology is given by a connected graph G = (V, E) with n =
|V| nodes"; "Thus, for any r > 0, Gr is any connected spanning subgraph of the
original graph G" ([Das2026Broadcast] §2, PDF p. 6): `InstanceOk` asks G
connected and of the variant's topology, `AdvOk` that every snapshot be a
connected spanning subgraph of G.

Agents: "autonomous entities with distinct identifiers", "its own internal
memory", "initially located at distinct nodes", "the same deterministic
algorithm" (§2, PDF p. 6): agents `Fin team` with an injective start
(`InstanceOk`), one program for every team (`BUniformProgram`), the history of
observations as memory. The paper counts the k ignorant agents besides the
source, so the team is k + 1 and `InstanceOk` asks `2 ≤ team` (k ≥ 1);
`initial := .dispersed`.

Visibility and time: "They have global visibility and they move in synchronous
steps"; "During each round r, each agent can see the graph Gr and the location
of all agents" (§2, PDF p. 6); "we shall describe the algorithms in a
centralized manner" (PDF p. 7): `timing := .sync`; the step receives the
snapshot, the positions of the agents, which agents are informed, and the
earlier observations (`Obs`).

Engine finding BA1: the step also receives the node names `Fin n` and the
underlying graph G, through the field `BAlgorithm.step` of
`Assemble/BroadcastAgents.lean`, which the source does not grant. Lower bounds
over the model are at least as strong as the source's; an upper-bound proof
may use G only for what the snapshot determines. Port labels (§2, PDF p. 6)
are not modelled; under global visibility they are not read.

Adversary: "The adversary can decide the initial placement of all the agents"
and "may have knowledge of the algorithm" (§2, PDF p. 7): the start belongs to
the instance, the source is agent 0, and `BSolves` quantifies over every
admissible adversary, a function of the whole state of the run (`BAdversary`).

Communication: "when two agents are at the same node, they can communicate"
and information is "transferred only when agents meet physically" (§1, PDF p.
3); "the agent arrives at its destination node at the end of the round" (§2,
PDF p. 6): an agent is informed when it ends a round on a node with an agent
informed before the round (`BState.next`); agents crossing on an edge are
never at the same node and do not meet, and an informed agent acts as a
source. `communication := .local`; no faults (f = 0).

The lower-bound row: [Moses2026Broadcasting] Lemma 22 (PDF p. 9: "On any graph
G and for any number of agents k, the time for Agents to win BROADCAST(G, k)
is at least r/2, where r is the longest shortest distance between a
knowledgeable and ignorant agent at the beginning") and Theorem 23 (PDF p. 10:
"On a tree T of diameter d, Adversary can force an Agents win of BROADCAST(T,
2) to take at least time d/2", by "simply placing the two agents at opposite
ends of the diameter"). The game of Definition 1 (PDF p. 2) is dynamic, but on
a tree Adversary "is restricted to choosing the whole graph at every time
step" (§2.1, PDF p. 3), the static model of this variant; the row's witness is
a path of N + 2 nodes with the two agents at opposite ends (`lb_static`,
`DiameterLower.lean` 194). Moses counts every agent ("Adversary places k − 1
ignorant agents and 1 knowledgeable agent", PDF p. 2), so BROADCAST(T, 2) is
the team of two agents of the row.

Upper-bound program: `walkProgram` ("every agent walks towards the source
agent", `DiameterLower.lean` 229), whose step is `meetStep` and ignores G
(`Core.lean` 22). Under BA1 this is harmless here, since the snapshot is G
itself.

Goal and measures: broadcast is solved when some round has every agent
informed, against every admissible adversary: `BSolves`, read by the family
goal `broadcastGoal`. The variant's rows read both the team and `instanceTime`
against `diameter w = graphDiameter w.G` (`Assemble/BroadcastAgents.lean`
331): the row is `O(D)` in the graph's diameter D; the source's D is the
distance of the farthest agent from the source and at most the diameter, so
the row follows from Observation 3.1; `scripts/formalize.py`
`DIAMETER_VARIANTS` records the reading. -/
noncomputable def model_static : Model :=
  assembleT axes_static familyGoal

/-- The team belongs to the instance. -/
theorem model_static_teamAt (u : model_static.Algo) (w : model_static.World) :
    model_static.teamAt u w = model_static.team w := by
  exact assembleT_teamAt _ _ u w

end MobilityMatters.Survey.BroadcastAgents.Models
