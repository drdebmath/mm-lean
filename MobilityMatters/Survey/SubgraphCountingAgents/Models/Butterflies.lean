module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Bipartite
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.SubgraphCountingAgents.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.SubgraphCountingAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `butterflies` of the family `subgraph-counting-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Butterfly counting in bipartite graphs" of
the family `subgraph-counting-agents`, as the survey records them:
`communication = local`, `direction = undirected`, `dynamics = static`,
`ids = unique`, `initial = dispersed`, `timing = sync`,
`topology = bipartite`. The axes the variant does not record are the defaults
of the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_butterflies : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .local
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .bipartite
  initial := .dispersed
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide
  -- the label space: Chand2025Butterfly §2.1 (p. 2): "n agents, each with a unique ID from [0,
  -- n^O(1)]" (counted; only c = 2 is formalised; hub task 318, reversing task 128 D3)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "Butterfly counting in
bipartite graphs" of the family `subgraph-counting-agents`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_butterflies : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Bipartite.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.SubgraphCountingAgents.Goal.meaning

/-- The **model** of the variant "Butterfly counting in bipartite graphs" of
the family `subgraph-counting-agents`: every node of a bipartite graph reports
the number of butterflies through it ([Chand2025Butterfly]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Chand2025Butterfly] and their Lean reading** (hub task
128, 17 Nov 2026).

Graph: "an n node arbitrary, simple, connected bipartite graph with a maximum
degree ∆" (§1.1, p. 2): `topology := .bipartite` (`IsBipartiteTopology` and
connected).

Agents: "n agents, each with a unique ID from [0, n^O(1)]" (§2.1, p. 2):
`ids := .unique`, `labelSpace := .powTeam 2` (labels at most n², counted in
memory; the source allows any constant exponent, only c = 2 is formalised: a
declared deviation, hub task 318, reversing task 128 D3; then log λ = O(log
n), so the row states the bounds in log n); the team size k = n is a
hypothesis of the rows (`team = size`), the axis is `count := .kLeN`.

Start: "One agent per node (dispersed initial configuration)" (§2.1, p. 2):
`initial := .dispersed`.

Time: "Agents operate in synchronous rounds" (§2.1, p. 2): `timing := .sync`;
the start delay (`start := .delay`) is inert under synchronous timing (the
delay is 0).

Communication: only the agents at the same node talk (§2.1, p. 2):
`communication := .local`.

Goal: "The agents compute the number of butterflies associated with each node
(local count)" (§2.2, p. 2): in some round every node carries an agent and
every agent reports the number of butterflies through its node
(`Survey.SubgraphCountingAgents.ReportsEveryNode`, read in a round by the
family goal); the time is the first such round. The termination axis
(`termination := .return_`) is not read by the goal.

NOT MODELLED: "highest ID λ; known to all the agents" (§1.1, p. 2) is a
precondition of Theorems 3.5 and 4.4; the model has `knowledge := .none`, so a
row over this model is stronger than the source (STATED ONLY). NOT MODELLED:
the engine gives every agent an upper bound `D` on the degrees, which the
source does not grant, and the rows read `D ≥ Δ` for `Δ`: a positive row is
then weaker than the source on that axis (declared deviation, hub task 318).
NOT STATED: the total butterfly count (Theorem 4.4(2)). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTSpace axes_butterflies familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_butterflies : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTSpace axes_butterflies familyGoal false parts_butterflies

/-- The team belongs to the instance. -/
theorem model_butterflies_teamAt (u : model_butterflies.Algo) (w : model_butterflies.World) :
    model_butterflies.teamAt u w = model_butterflies.team w := by
  rfl

end MobilityMatters.Survey.SubgraphCountingAgents.Models
