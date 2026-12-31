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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Large
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollaborativeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `large_global` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Large teams, complete communication" of the
family `collaborative-exploration`, as the survey records them:
`communication = global`, `connectivity = free`, `direction = undirected`,
`dynamics = static`, `node-ids = labelled`, `team = large`, `timing = sync`.
The axes the variant does not record are the defaults of the family. The
**fault budget** of the variant is `f = 0`: the number of agents that may
misbehave is a parameter of the variant and not of the instance. -/
def axes_large_global : GraphAgentAxes where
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
  team := .large
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide
  -- the label space: Fraigniaud2006Collective / Dereniowski2015Fast: "Agents have unique
  -- identifiers, which allows agents located at the same node and having the same exploration
  -- history to differentiate their actions" (range unspecified; memory not measured)
  labelSpace := .any

/-- The **meanings of the assumptions** of the variant "Large teams, complete
communication" of the family `collaborative-exploration`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_large_global : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Large.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The **model** of the variant "Large teams, complete communication" of the
family `collaborative-exploration`: a team of agents visits every node of the
graph ([Fraigniaud2006Collective]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 181, ruling of 19 Nov 2026): [Dereniowski2015Fast] pp.37-38 (§1.1, Table
1), Thm 2.2 p.42, Thm 3.3-3.4 p.46, Thm 4.1 pp.47-48.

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

Team (`team := .large`, `n ≤ k`, Team/Large.lean) is wider than the sources'
class k ≥ D n^c, c > 1: the rows carry the class premise (`LargeTeamClass`,
`LargeTeamDepthLower`, CollaborativeLower.lean); for k = n the bound O(D)
fails ([Disser2020General] Thm 2.5). Thm 4.1 for 0 < c < 1 (teams D n^c < n)
is not admitted: NOT FORMALISED.

Communication (GA-global, fixed by hub task 362): `communication := .global`
is read with the global view (every agent reads the lights of every other
agent, wherever it is); Dereniowski p.38 "all agents have complete knowledge
of the explored subgraph", which the programs must keep in their lights. The
result row (Thm 3.3, global bullet, D(1 + 1/(c-1) + o(1)), known n) is NOT
STATED: it needs known n (GA-known-n, planned 141). The lower bound (Thm 4.1
(i)) and the Θ(D) optimality (upper half Thm 3.4, local, n unknown; GA-nbr-ids
declared) are STATED ONLY; the proof of the lower bound and the refutation of
the upper half, both over the co-located run, were withdrawn by #362. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_large_global familyGoal` of the old engine,
-- by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_large_global : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_large_global familyGoal false parts_large_global

/-- The team belongs to the instance. -/
theorem model_large_global_teamAt (u : model_large_global.Algo) (w : model_large_global.World) :
    model_large_global.teamAt u w = model_large_global.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.CollaborativeExploration.Models
