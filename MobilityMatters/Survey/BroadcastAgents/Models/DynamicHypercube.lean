module

public import MobilityMatters.Assemble.BroadcastAgents
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BroadcastAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `dynamic_hypercube` of the family `broadcast-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BroadcastAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents

/-- The **axes** of the variant "Dynamic hypercubes" of the family
`broadcast-agents`, as the survey records them: `communication = local`,
`direction = undirected`, `dynamics = 1-interval`, `ids = unique`,
`initial = dispersed`, `timing = sync`, `topology = hypercube`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_dynamic_hypercube : BroadcastAxes where
  communication := .local_
  direction := .undirected
  dynamics := .oneInterval
  ids := .unique
  initial := .dispersed
  timing := .sync
  topology := .hypercube

/-- The **model** of the variant "Dynamic hypercubes" of the family
`broadcast-agents`: against every admissible adversary (a connected spanning
subgraph of the graph in every round, the graph itself when it is static),
some round has every agent holding the message ([Das2026Broadcast], §2).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Das2026Broadcast] and their Lean reading** (hub task
176, 18 Nov 2026).

Graph class: the hypercube H_d, "n = 2^d nodes", adjacent when the labels
"differ in exactly one bit" (Definition 6.2, PDF p. 21):
`topology := .hypercube` (`IsHypercube`, any dimension j). Hypercubes are
bipartite, so Lemma 6.2 (PDF p. 19) with Observation 3.3 (PDF p. 8) applies;
Q_1 and Q_2 by Observation 3.2 (PDF p. 7) and Theorem 6.2 (PDF p. 18).

Graph: "a connected graph G = (V,E) with n = |V| nodes"; "for any r > 0, Gr is
any connected spanning subgraph of the original graph G" ([Das2026Broadcast]
§2, PDF p. 6): `InstanceOk` (G connected) and `AdvOk` (every snapshot
`adv s ≤ G` and connected), `dynamics := .oneInterval`.

Agents: "autonomous entities with distinct identifiers", "its own internal
memory", "initially located at distinct nodes", "the same deterministic
algorithm" (§2, PDF p. 6): agents `Fin team` with an injective start, one
uniform program (`BUniformProgram`), the history of observations as memory.
The paper counts k ignorant agents besides the source: the team is k + 1, and
`InstanceOk` asks `2 ≤ team` (k ≥ 1).

Visibility and time: "They have global visibility and they move in synchronous
steps"; "During each round r, each agent can see the graph Gr and the location
of all agents" (§2, PDF p. 6), "we shall describe the algorithms in a
centralized manner" (PDF p. 7): `timing := .sync`, the step reads the
snapshot, the positions, the informed agents and the history (`Obs`).

Engine finding BA1: the step also receives the node names `Fin n` and the
underlying graph G, through the field `BAlgorithm.step` of
`Assemble/BroadcastAgents.lean`, which the source does not grant. Lower bounds
over the model are at least as strong as the source's; an upper-bound proof
may use G only for what the snapshot determines. The proved upper bounds use
`holeProgram`, whose `holeStep` reads `colourOf G` (`HoleProgram.lean`):
harmless, since a connected spanning snapshot of a connected bipartite G has
the same bipartition, and on K_n G = ⊤ is fixed by n. Port labels (§2, PDF p.
6) are not modelled; under global visibility they are not read.

Adversary: "The adversary can decide the initial placement of all the agents"
and "may have knowledge of the algorithm" (§2, PDF p. 7): the start belongs to
the instance, the source is agent 0, and `BSolves` quantifies over every
admissible adversary, a function of the whole state of the run (`BAdversary`).

Communication: "any two agents at a distance two can meet immediately in the
same round" (PDF p. 18): an agent is informed when it ends a round on a node
with an informed agent (`BState.next`), `communication := .local`; agents
crossing on an edge do not meet. Informed agents act as sources. No faults.

Goal: broadcast is solved when, against every admissible adversary, some round
has every agent informed: `BSolves`, read by the family goal `broadcastGoal`.
The paper states no time bound for these graph classes; the rows read the team
only. -/
noncomputable def model_dynamic_hypercube : Model :=
  assembleT axes_dynamic_hypercube familyGoal

/-- The team belongs to the instance. -/
theorem model_dynamic_hypercube_teamAt (u : model_dynamic_hypercube.Algo) (w : model_dynamic_hypercube.World) :
    model_dynamic_hypercube.teamAt u w = model_dynamic_hypercube.team w := by
  exact assembleT_teamAt _ _ u w

end MobilityMatters.Survey.BroadcastAgents.Models
