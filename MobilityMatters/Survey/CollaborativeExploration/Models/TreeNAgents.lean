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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.KEqN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollaborativeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `tree_n_agents` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Trees with $k = n$ agents" of the family
`collaborative-exploration`, as the survey records them:
`communication = global`, `connectivity = free`, `direction = undirected`,
`dynamics = static`, `node-ids = labelled`, `team = k-eq-n`, `timing = sync`,
`topology = tree`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_tree_n_agents : GraphAgentAxes where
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
  team := .kEqN
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide
  -- the label space: Fraigniaud2006Collective / Dereniowski2015Fast: "Agents have unique
  -- identifiers, which allows agents located at the same node and having the same exploration
  -- history to differentiate their actions" (range unspecified; memory not measured)
  labelSpace := .any

/-- The **meanings of the assumptions** of the variant "Trees with $k = n$
agents" of the family `collaborative-exploration`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_tree_n_agents : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.KEqN.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The **model** of the variant "Trees with $k = n$ agents" of the family
`collaborative-exploration`: a team of agents visits every node of the graph
([Fraigniaud2006Collective]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the source of the variant and their Lean reading** (hub
task 184, ruling of 19 Nov 2026): [Disser2020General] (arXiv 1610.01753)
pp.1-2 (model), Sect. 2 p.5 (D² by breadth-first phases; Thm 2.5, D²/3), proof
p.10; Sect. 1 p.2 (the distance bound Ω(n/k + D)).

Graph: a tree, undirected, port-labelled by the adversary, labelled nodes, no
node memory: `topology := .tree`, `nodeIds := .labelled`,
`nodeMemory := .none`. Disser p.2: "vertices are distinguishable" (and on
trees it makes no difference).

Start and team: all k = n agents at the root (Disser p.5 "all k agents start
at the root"): `initial := .rooted`, `team := .kEqN`. Labels `.any`: the
agents are distinguishable, memory is "unlimited" (p.2) and not measured; no
row reads memory.

Time: synchronous rounds (`timing := .sync`, "moves are simultaneous", p.2),
measured to the first round at which every node has been visited
(`TeamExploresBy`), the end of Disser's game ("all vertices ... are visited",
p.6). Termination `.return_` is inert.

Measures: `depth` is the eccentricity of the root, Disser's height D (p.2).
The program's degree bound D ≥ Δ (finding "degree bound D") helps only upper
rows; for the lower rows the adversary chooses it. The obligations take a free
`measures` argument; a row counts only at `measures axes_tree_n_agents` (its
`_at_model` pin; family follow-up #364).

Communication (engine finding GA-global, fixed by hub task 362, 26 Nov 2026):
`communication := .global` is read with the global view: every agent reads the
lights of every other agent, wherever it is (co-located lights as in finding
E4); the view gives no positions. Disser p.1-2 lets the agents "communicate
globally", and the D-phase breadth-first search (p.5) uses the shared map,
which the programs must keep in their lights. The D² row is STATED ONLY; it is
expected true by a local algorithm whose agents record their node (labelled
nodes) and ignore far agents, [Augustine2018Tradeoffs] Thm 6 p.12 (dispersion
of n robots in O(D²) rounds on rooted trees with co-located communication;
with k = n dispersion visits every node), with the E3 caveat of hub task 180
(2) (argued, not Lean-checked); the proof over the co-located run
(`logNProgram`) was withdrawn by #362. Lower bounds transfer: the model's
programs are among Disser's strategies (Thm 2.5, argued). A survey row
[Fraigniaud2006Collective] O(D + n/log n) (Lemma 3.3 p.170, complete
communication) would be STATED ONLY, as tree-global R1. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_tree_n_agents familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_tree_n_agents : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_tree_n_agents familyGoal false parts_tree_n_agents

/-- The team belongs to the instance. -/
theorem model_tree_n_agents_teamAt (u : model_tree_n_agents.Algo) (w : model_tree_n_agents.World) :
    model_tree_n_agents.teamAt u w = model_tree_n_agents.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.CollaborativeExploration.Models
