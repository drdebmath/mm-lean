module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# The model of the variant `tree_rooted` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Rooted trees" of the family `dispersion`, as
the survey records them: `communication = local`, `count = k-le-n`,
`direction = undirected`, `dynamics = static`, `faults = none`,
`ids = unique`, `initial = rooted`, `timing = sync`, `topology = tree`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_tree_rooted : GraphAgentAxes where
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

/-- The **meanings of the assumptions** of the variant "Rooted trees" of the
family `dispersion`: one value file per assumption the engine reads, and the
goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_tree_rooted : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Rooted trees" of the family `dispersion`:
the agents disperse: no node hosts two of them ([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 217, ruling of 19 Nov 2026): [Augustine2018Tradeoffs] (arXiv full
version) Thm 6 p. 12 (Algorithms 5-7, Rooted-Tree-LogN, pp. 11-13; proof pp.
13-14) and Thm 2 p. 6; [Kshemkalyani2025Almost] Thm 6.1 p. 19 (rooted, SYNC;
Lemmas 8-9); [Disser2020General] (arXiv 1610.01753v1) Thm 2.5 p. 5.

Graph: a tree, `topology := .tree` (`Graphs.IsTreeTopology` =
`SimpleGraph.IsTree`, which includes connectivity), undirected, anonymous
nodes, adversarial ports (GA-ports), no node memory. D in the rows is
`Model.diameter` (the diameter of the tree); [Augustine2018Tradeoffs]'s D is
the height d of the rooted tree ("a total of O(d²) = O(D²) rounds", proof p.
14); height ≤ diameter, so its bound implies the row. The degree bound the
program receives stands for the sources' ∆ (graph-agent finding "degree bound
D", declared).

Start: all agents on one node chosen by the adversary, `initial := .rooted`,
read as `Graphs.Rooted` (`Graphs/Agents.lean` l. 265), matching
[Augustine2018Tradeoffs] §4.4 p. 11 ("all robots start at one node called the
root") and [Kshemkalyani2025Almost] p. 3 (rooted initial configuration).

Knowledge: `knowledge := .none` (GA-known-n). [Augustine2018Tradeoffs] §2.1 p.
4 gives the robots n and m, but Rooted-Tree-LogN (Algorithm 7 p. 13) reads
neither: it stops on its fully_dispersed bit; the reading is faithful for this
row.

Agents: k ≤ n, `count := .kLeN`, identifiers in [0, k), the label space
`.team`, charged clog2 k bits unless the program is label-blind (graph-agent
finding "identifier charge"); [Augustine2018Tradeoffs] p. 4 writes [1, c log
n] (apparently [1, n^c], as for `base`, hub task 198) and
[Kshemkalyani2025Almost] p. 3 draws the identifiers from [1, k^O(1)]: declared
deviation, the label space is narrower than the sources', so the upper rows
are easier (no `LABEL_SPACES` change). The Ω(log k) memory row holds in the
engine by the identifier charge (`CountedMemoryTree`), not by
[Augustine2018Tradeoffs]'s counting argument (Thm 2 p. 6, k = n).

Memory: counted (`composeTCounted`): ⌈log₂⌉ of the used memory contents plus
the identifier charge, so a stored port costs by the ports used, not by log ∆;
[Augustine2018Tradeoffs] p. 13 counts O(log ∆) per port and O(log n) or O(log
D) per counter, O(log n) in total at k = n.

Communication: local; co-located agents read the lights of the previous round,
one Look per round (findings E2, E3, E4). Rooted-Tree-LogN only reads
co-located values (Algorithm 7 l. 31 and l. 34-35; Algorithm 6 l. 3), never
writes into a co-located robot (finding N1 not used) and needs no follow
primitive. Its simulation through co-located pre-compute lights is argued, not
Lean-checked.

Start and time: synchronous rounds, `timing := .sync`, the start delay inert.
The time is the stabilisation time (dispersed and frozen), not the source's
termination; the termination axis `.return_` is inert (finding "stabilisation
vs termination"). In Rooted-Tree-LogN the settled robots keep moving between
their node and its parent until their subtree is fully dispersed (Algorithm 7
l. 26-32), and all robots stop at their nodes at the end of stage d + 1 (proof
p. 14), so the configuration is frozen from then on and the stabilisation
reading still gives O(D²). No faults.

The Ω(D²) row transfers from collaborative tree exploration
([Disser2020General] Thm 2.5 p. 5: labelled nodes, global communication, all
agents at a common vertex, k = n; via [Augustine2018Tradeoffs] §3.1 p. 5): a
rooted start with k = n is admitted, a dispersed configuration with k = n
occupies every node, engine agents see less than the source's explorers (the
adversary sets the degree bound to n − 1 and gives every parent edge port 0,
finding E4), and height ≤ diameter ≤ 2·height. This transfer is argued, not
Lean-checked (the row is STATED ONLY). The bound is existential in D (height
⌈√log n⌉, proof pp. 11-12), not universal.

Rows: [Augustine2018Tradeoffs] Thm 6 is FAITHFUL (height read as the diameter,
implied) and STATED ONLY; [Kshemkalyani2025Almost] Thm 6.1 is PROVED in the
engine by the group DFS
(`GroupDFSRows.obligation_Kshemkalyani2025Almost_tree_rooted_1_dfs`, at most
4k + 3 rounds), not by the source's algorithm; the Ω(log k) memory row is
PROVED by the identifier charge
(`CountedMemoryTree.obligation_lb_Augustine2018Tradeoffs_tree_rooted_1_nonvacuous`);
the memory optimality row carries the time O(D²) of the best row (generator
convention) and waits on [Augustine2018Tradeoffs] Thm 6; the two open
questions are text only (comments in the claims file). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_tree_rooted familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_tree_rooted : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_tree_rooted familyGoal false parts_tree_rooted

/-- The team belongs to the instance. -/
theorem model_tree_rooted_teamAt (u : model_tree_rooted.Algo) (w : model_tree_rooted.World) :
    model_tree_rooted.teamAt u w = model_tree_rooted.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
