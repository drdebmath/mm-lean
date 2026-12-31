module

public import MobilityMatters.Assemble.BroadcastAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BroadcastAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `dynamic_ring` of the family `broadcast-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BroadcastAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents

/-- The **axes** of the variant "Dynamic rings" of the family
`broadcast-agents`, as the survey records them: `communication = local`,
`direction = undirected`, `dynamics = 1-interval`, `ids = unique`,
`initial = dispersed`, `timing = sync`, `topology = ring`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_dynamic_ring : BroadcastAxes where
  communication := .local_
  direction := .undirected
  dynamics := .oneInterval
  ids := .unique
  initial := .dispersed
  timing := .sync
  topology := .ring

/-- The **model** of the variant "Dynamic rings" of the family
`broadcast-agents`: against every admissible adversary (a connected spanning
subgraph of the graph in every round, the graph itself when it is static),
some round has every agent holding the message ([Das2026Broadcast], §2).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Das2026Broadcast] and their Lean reading** (hub task
177, 19 Nov 2026; audit of the variant `dynamic-ring`, contract approved 18
Nov 2026).

Graph class: the ring C_n. "If G is a ring of size n ≥ 5, then broadcast can
be solved if and only if k ≥ 2. If G is a ring of size n < 5, then broadcast
can be solved for any k ≥ 1" (Theorem 4.1, PDF p. 8): `topology := .ring`, the
cycle on `3 ≤ n` nodes labelled by `ZMod n`, where `x` is adjacent to `x ± 1`;
`dynamics := .oneInterval`. "In each round, the adversary can remove an edge
on the shortest path between the two agents" (PDF p. 8): a connected spanning
subgraph of C_n is C_n minus at most one edge, which is what `AdvOk` admits.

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

Upper-bound program: `ringThreeAlg` (`Core.lean` 853; row `ring_three`,
`TeamShapes.lean` 103) reads G through `IsRing G` and the orientation chosen
from it (`ringThreeStep`, `Core.lean` 834-837). Harmless under BA1: on a ring
the snapshot determines G, since a path on n nodes extends to one cycle C_n
only.

Goal and measures: broadcast is solved when some round has every agent
informed, against every admissible adversary: `BSolves`, read by the family
goal `broadcastGoal`. The variant's rows read the team only; the source
analyses no time for rings (Theorem 4.1 speaks of "eventually"), so no row
reads `instanceTime`. -/
noncomputable def model_dynamic_ring : Model :=
  assembleT axes_dynamic_ring familyGoal

/-- The team belongs to the instance. -/
theorem model_dynamic_ring_teamAt (u : model_dynamic_ring.Algo) (w : model_dynamic_ring.World) :
    model_dynamic_ring.teamAt u w = model_dynamic_ring.team w := by
  exact assembleT_teamAt _ _ u w

end MobilityMatters.Survey.BroadcastAgents.Models
