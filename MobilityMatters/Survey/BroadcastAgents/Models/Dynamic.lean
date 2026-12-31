module

public import MobilityMatters.Assemble.BroadcastAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BroadcastAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `dynamic` of the family `broadcast-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BroadcastAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents

/-- The **axes** of the variant "Dynamic graph, any topology" of the family
`broadcast-agents`, as the survey records them: `communication = local`,
`direction = undirected`, `dynamics = 1-interval`, `ids = unique`,
`initial = dispersed`, `timing = sync`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_dynamic : BroadcastAxes where
  communication := .local_
  direction := .undirected
  dynamics := .oneInterval
  ids := .unique
  initial := .dispersed
  timing := .sync
  topology := .arbitrary

/-- The **model** of the variant "Dynamic graph, any topology" of the family
`broadcast-agents`: against every admissible adversary (a connected spanning
subgraph of the graph in every round, the graph itself when it is static),
some round has every agent holding the message ([Das2026Broadcast], §2).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Das2026Broadcast], [Moses2025Broadcast] and
[Moses2026Broadcasting] and their Lean reading** (hub task 175, 19 Nov 2026;
audit of the variant `dynamic`, contract approved 18 Nov 2026).

Graph class: an arbitrary connected graph, `topology := .arbitrary`,
`dynamics := .oneInterval`. The two later sources use the same dynamics: the
adversary may "remove ... edges" "such that the graph Gi(V, E \ E′) is still
connected" ([Moses2025Broadcast], PDF pp. 3-4), and "Adversary selects an
arbitrary connected spanning subgraph of G, Gt" ([Moses2026Broadcasting]
Definition 1, PDF p. 3); this is `AdvOk`.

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

Counting in the later sources: [Moses2025Broadcast] counts k ignorant agents
besides the source agents ("k ≥ 1 ignorant agents", Definition 1, PDF p. 5),
as Das does; [Moses2026Broadcasting] counts every agent ("Adversary places k −
1 ignorant agents and 1 knowledgeable agent", Definition 1, PDF p. 2).
[Moses2025Broadcast] grants "the complete topology of Gi including any edges
the adversary has deleted" (PDF p. 5), that is G, which BA1 lets the step
read; [Moses2026Broadcasting] is a game of perfect information. Its rule "If
multiple agents are located at the same vertex at time t and one is
knowledgeable at time t − 1, they all become knowledgeable at time t"
(Definition 1, PDF p. 3) is `BState.next`: only co-location at a node informs,
with the status before the round.

Upper-bound program: the row n − 1 (Observation 3.4, PDF p. 8) is proved with
`holeProgram` (`HoleProgram.lean`), whose `holeStep` passes `colourOf G` to
`meetTarget`, which reads the colour only when the closest informed and
ignorant agents are at snapshot distance 3. With at most one empty node that
pair is within distance 2 in every connected snapshot (`closest_le_two`,
"there is at most one empty node", PDF p. 8), so under BA1 the program reads
the snapshot only.

Goal and measures: broadcast is solved when some round has every agent
informed, against every admissible adversary: `BSolves`, read by the family
goal `broadcastGoal`. The generated rows read the team only; `instanceTime`,
the least round by which broadcast holds against every admissible adversary,
is the game time of [Moses2026Broadcasting], read only by its time lower bound
(Lemma 22, PDF p. 9), which has no generated declaration. -/
noncomputable def model_dynamic : Model :=
  assembleT axes_dynamic familyGoal

/-- The team belongs to the instance. -/
theorem model_dynamic_teamAt (u : model_dynamic.Algo) (w : model_dynamic.World) :
    model_dynamic.teamAt u w = model_dynamic.team w := by
  exact assembleT_teamAt _ _ u w

end MobilityMatters.Survey.BroadcastAgents.Models
