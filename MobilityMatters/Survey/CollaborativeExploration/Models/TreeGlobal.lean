module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree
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
# The model of the variant `tree_global` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Trees, complete communication" of the family
`collaborative-exploration`, as the survey records them:
`communication = global`, `connectivity = free`, `direction = undirected`,
`dynamics = static`, `node-ids = labelled`, `timing = sync`,
`topology = tree`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_tree_global : GraphAgentAxes where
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
  topology := .tree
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

/-- The **meanings of the assumptions** of the variant "Trees, complete
communication" of the family `collaborative-exploration`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_tree_global : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The **model** of the variant "Trees, complete communication" of the family
`collaborative-exploration`: a team of agents visits every node of the graph
([Fraigniaud2006Collective]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 183, ruling of 19 Nov 2026): [Fraigniaud2006Collective] §1.1 p.167, Lemma
3.3 p.170, Thm 4.1 p.175; [Cosson2023BFDN] p.1, Thm 1 p.4, §4.1 pp.11-12;
[Cosson2024Mining] p.1, Thm 1.1 p.3; [Cosson2024Potential] p.13, Thm 4.2 p.18;
[Cosson2026Polylog] (arXiv 2609.26789, preprint) Thm 1.2 p.2;
[Disser2020General] p.2, Thm 2.1 p.4.

Graph: a tree, undirected, port-labelled by the adversary, labelled nodes, no
node memory: `topology := .tree`, `nodeIds := .labelled`,
`nodeMemory := .none`. Fraigniaud's nodes are anonymous (p.167); labelled
nodes only add information, and for the lower bound "it makes no difference
whether nodes can be distinguished" (Disser p.2).

Start: all agents at the root (Fraigniaud p.167, BFDN p.1, Polylog p.1, Disser
p.2): `initial := .rooted`. Team: any k ≥ 1 (`team := .any`, labels `.any`,
memory not measured); k = 1 is met by depth-first search in 2(n-1) rounds;
Polylog needs k ≥ 2.

Time: synchronous rounds (`timing := .sync`; the start delay is inert),
measured to the first round at which every node has been visited
(`TeamExploresBy`). The upper-bound sources also return to the root
(Fraigniaud p.166, BFDN p.1, Potential p.13), a later event, so their bounds
imply the rows; Disser's goal is the engine's ("The goal is to visit all
vertices", p.2). Termination `.return_` is inert (the goal does not read it).

Measures: `depth` is the eccentricity of the start, the sources' D (BFDN p.4;
Fraigniaud's D is the diameter, within a factor 2); `maxDegree` is the true
maximum degree, BFDN's Δ (the program's degree bound D ≥ Δ only helps upper
rows, finding "degree bound D"). The obligations take a free `measures`
argument; a row counts only at `measures axes_tree_global`, its `_at_model`
pin (hub task 183 ruling (3); family follow-up #364).

Communication (engine finding GA-global, fixed by hub task 362, 26 Nov 2026):
`communication := .global` is read with the global view: every agent reads the
lights of every other agent, wherever it is; the view gives no positions, and
there are no whiteboards. The upper-bound sources assume complete
communication (Fraigniaud p.169) or write-read whiteboards (Thm 4.1 p.175),
all-to-all communication (BFDN p.1, p.4), unrestricted communication (Mining
p.1, Potential p.1, Polylog Thm 1.2 p.2). The rows R1-R5 need the sources'
shared map (or whiteboards), which the programs must keep in their lights
(STATED ONLY, open in the model). The only local-communication source bound is
BFDN Remark 4.1 p.12 (4n/(k-1) + D²(min{log k, log Δ} + 2), robots that
communicate when co-located, unbounded memory); it does not discharge R2.
Lower bounds transfer: the model's programs are among the sources' strategies
(R6, Disser Thm 2.1, argued; the view's `arrival` ports reveal nothing if the
adversary gives the parent edge port 0, engine finding E4); the proof of R6
over the co-located run was withdrawn by #362. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_tree_global familyGoal` of the old engine,
-- by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_tree_global : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_tree_global familyGoal false parts_tree_global

/-- The team belongs to the instance. -/
theorem model_tree_global_teamAt (u : model_tree_global.Algo) (w : model_tree_global.World) :
    model_tree_global.teamAt u w = model_tree_global.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.CollaborativeExploration.Models
