module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollaborativeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `graphs_global` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Arbitrary graphs, complete communication" of
the family `collaborative-exploration`, as the survey records them:
`communication = global`, `connectivity = free`, `direction = undirected`,
`dynamics = static`, `node-ids = labelled`, `timing = sync`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_graphs_global : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .global
  timing := .sync
  nodeMemory := .none
  nodeIds := .labelled
  topology := .arbitrary
  initial := .rooted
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
  -- the label space: Fraigniaud2006Collective / Dereniowski2015Fast: "Agents have unique
  -- identifiers, which allows agents located at the same node and having the same exploration
  -- history to differentiate their actions" (range unspecified; memory not measured)
  labelSpace := .any

/-- The **meanings of the assumptions** of the variant "Arbitrary graphs,
complete communication" of the family `collaborative-exploration`: one value
file per assumption the engine reads, and the goal of the family (the split of
the engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_graphs_global : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The **model** of the variant "Arbitrary graphs, complete communication" of
the family `collaborative-exploration`: a team of agents visits every node of
the graph ([Fraigniaud2006Collective]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 181, ruling of 19 Nov 2026): [Cosson2023BFDN] p.1, §4.3 Prop. 7 p.14;
[Cosson2026Polylog] (preprint) p.3.

Graph: arbitrary connected undirected graphs, port-labelled by the adversary,
labelled nodes, no node memory: `topology := .arbitrary`,
`nodeIds := .labelled`, `nodeMemory := .none`; the agent reads only the label
of its own node. Start: all agents at the origin (Dereniowski p.38 "Initially,
a set A of k agents is located at r"; BFDN p.1, p.13): `initial := .rooted`.

Neighbour identifiers (engine finding GA-nbr-ids): the view has entry, degree,
`arrival` ports, own and co-located lights, board and the own node's label
only; Dereniowski2015Fast §1.1 p.38 gives a visiting agent the identifiers of
all of N(v) and uses them (Lemma 3.1 p.45). Graph upper rows whose source
reads them are statements in a poorer model (declared deviation; transfer
argued, not checked); on trees no difference; lower bounds transfer.

Time: synchronous rounds (`timing := .sync`; the start delay is inert),
measured to the first round at which every node has been visited
(`TeamExploresBy`), Dereniowski's definition (p.38); BFDN's runtime ends later
(all edges, return), so its bounds imply the rows. Termination `.return_` is
inert. Memory is not measured (`labelSpace := .any`; Dereniowski p.38 "We do
not explicitly bound the memory resources of agents").

Measures: `depth` is the eccentricity of the start, Dereniowski's D (p.38) and
BFDN's D ("radius ... the maximum distance between a node and the origin",
§4.3 p.14); `maxDegree` is the true Δ; `M.edges` is the number of edges. The
obligations take a free `measures` argument; a row counts only at its
`_at_model` pin (hub task 183 ruling (3); #364).

Knowledge (GA-known-n): `knowledge := .none`; no knowledge value gives n.
Dereniowski Thms 2.2, 2.5, 3.3 (pp.42, 45, 46) assume "knowledge of n"; Thm
3.4 (p.46, O(D)) does not.

Team: any k ≥ 1 (`team := .any`).

Communication (GA-global, fixed by hub task 362): `communication := .global`
is read with the global view (every agent reads the lights of every other
agent, wherever it is); BFDN p.1 "robots can communicate and compute at no
cost".

Distance oracle (GA-map): BFDN Prop. 7 assumes "the k robots are aware at all
times of their distance to the origin" (p.14) and says "without further
assumption, the guarantees of BFDN do not generalize to graphs"; no knowledge
value gives that distance. The row [Cosson2023BFDN] is NOT STATED
(`RESULT_NOT_STATED`); restate after planned 366 (with a distance value). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_graphs_global familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_graphs_global : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_graphs_global familyGoal false parts_graphs_global

/-- The team belongs to the instance. -/
theorem model_graphs_global_teamAt (u : model_graphs_global.Algo) (w : model_graphs_global.World) :
    model_graphs_global.teamAt u w = model_graphs_global.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.CollaborativeExploration.Models
