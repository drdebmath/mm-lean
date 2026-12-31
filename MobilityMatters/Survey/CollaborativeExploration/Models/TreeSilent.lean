module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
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
# The model of the variant `tree_silent` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Trees, no communication" of the family
`collaborative-exploration`, as the survey records them:
`connectivity = free`, `direction = undirected`, `dynamics = static`,
`node-ids = labelled`, `timing = sync`, `topology = tree`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_tree_silent : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .none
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

/-- The **meanings of the assumptions** of the variant "Trees, no
communication" of the family `collaborative-exploration`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_tree_silent : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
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

/-- The **model** of the variant "Trees, no communication" of the family
`collaborative-exploration`: a team of agents visits every node of the graph
([Fraigniaud2006Collective]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the source of the variant and their Lean reading** (hub
task 184, ruling of 19 Nov 2026): [Fraigniaud2006Collective] Sect. 1 p.166,
Sect. 1.1 p.167 (the no-communication scenario), Sect. 1.3 p.168, Thm 3.1
p.172, Thm 5.1 p.176.

Graph: a tree, undirected, port-labelled by the adversary, no node memory:
`topology := .tree`, `nodeMemory := .none`. Labelled nodes (`nodeIds :=
.labelled`, from the survey axis): Fraigniaud's network is anonymous ("nodes
are not labeled", p.167); labelled nodes give the agents more information than
the source's anonymous ones. Kept (ruling (7) of hub task 184): the change
would reopen the PROVED rows and affects no row; the lower row is proved with
labels in the view, i.e. for stronger agents than the source's.

Start and team: k robots at the root (p.167 "k robots initially located at the
root r"), any k ≥ 1: `initial := .rooted`, `team := .any`. Labels `.any`
("Robots have distinct identifiers", p.167); memory not measured.

Communication: `communication := .none`, so the programs are `Silent`
(co-located memories hidden). The view still shows the number of co-located
agents and the `arrival` ports (finding E4), more than the source's robots,
which know "only the route [they] traversed ... and degrees of all nodes
[they] visited" (p.167); the lower row is over the count-blind class
(`TreeSilentPrecondition.countBlindClass`, `PROGRAM_CLASS` of
`scripts/formalize.py` ) read from that sentence.

Time: synchronous steps (p.167 "At every exploration step, every robot either
traverses an edge ... or remains"), measured to the first round at which every
node has been visited (`TeamExploresBy`). Fraigniaud's exploration also
returns to the root (p.166), which the goal does not read (termination
`.return_` is inert); on a tree every node visited is every edge traversed, so
the model's time is at most the source's and the first-visit optimum is within
a factor 2 of the source's opt (opt ≥ 2(n-1)/k, p.172); the competitive rows
agree up to that factor.

Measures: `depth` is the eccentricity of the root; Fraigniaud's D is the
diameter (p.168), within a factor 2. The obligations take a free `measures`
argument; a row counts only at `measures axes_tree_silent` (family follow-up
#364). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_tree_silent familyGoal` of the old engine,
-- by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_tree_silent : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_tree_silent familyGoal false parts_tree_silent

/-- The team belongs to the instance. -/
theorem model_tree_silent_teamAt (u : model_tree_silent.Algo) (w : model_tree_silent.World) :
    model_tree_silent.teamAt u w = model_tree_silent.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.CollaborativeExploration.Models
