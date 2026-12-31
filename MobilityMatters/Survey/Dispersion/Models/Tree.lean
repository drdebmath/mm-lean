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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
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
# The model of the variant `tree` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Trees" of the family `dispersion`, as the
survey records them: `communication = local`, `count = k-le-n`,
`direction = undirected`, `dynamics = static`, `faults = none`,
`ids = unique`, `timing = sync`, `topology = tree`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_tree : GraphAgentAxes where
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
  initial := .arbitrary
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

/-- The **meanings of the assumptions** of the variant "Trees" of the family
`dispersion`: one value file per assumption the engine reads, and the goal of
the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_tree : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Trees" of the family `dispersion`: the
agents disperse: no node hosts two of them ([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 216, ruling of 19 Nov 2026): [Augustine2018Tradeoffs] Thm 3 p. 7, Thm 2
p. 6; [Kshemkalyani2025Almost] Thm 8.1 p. 21 (proof sketched);
[Disser2020General] (arXiv 1610.01753v1) Thm 2.5 p. 5.

Graph: a tree, `topology := .tree` (`Graphs.IsTreeTopology` =
`SimpleGraph.IsTree`, which includes connectivity), undirected, anonymous
nodes, adversarial ports, no node memory. D in the rows is `Model.diameter`
(the diameter of the tree); the degree bound the program receives stands for
the sources' ∆ (graph-agent finding "degree bound D", declared).

Knowledge: `knowledge := .none`. [Augustine2018Tradeoffs] §2.1 p. 4 gives the
robots n and m and uses n only for the 2n-round counter of its termination (p.
6): NOT MODELLED; the row of Thm 3 is stronger than its source (kept) and is
proved without it (tour walker).

Agents: k ≤ n, `count := .kLeN`, identifiers in [0, k), the label space
`.team`, charged clog2 k bits unless the program is label-blind (graph-agent
finding "identifier charge"); [Kshemkalyani2025Almost] draws the identifiers
from poly(k): declared deviation, the label space is narrower than the
source's, so the upper rows are easier (as for `base`, hub task 198).
Co-located agents read and write one another's memory (finding N1). The Ω(log
k) memory row holds in the engine by the identifier charge
(`CountedMemoryTree`), not by [Augustine2018Tradeoffs]'s counting argument
(Thm 2 p. 6).

Start and time: arbitrary initial configuration (admits rooted starts);
synchronous rounds, the start delay inert. The time is the stabilisation time
(dispersed and frozen), not the sources' termination; the termination axis
`.return_` is inert (finding "stabilisation vs termination"). No faults.

The Ω(D²) row transfers from collaborative tree exploration
([Disser2020General], labelled nodes, global communication; via
[Augustine2018Tradeoffs] §3.1 p. 5): a rooted start with k = n is admitted,
engine agents see less than the source's explorers (the adversary sets the
degree bound to n − 1 and gives every parent edge port 0, finding E4), and
height ≤ diameter ≤ 2·height. This transfer is argued, not Lean-checked (the
row is STATED ONLY). The bound is existential in D (height ⌈√log n⌉, p. 5),
not universal.

Findings E2-E6 and GA-global are cited (no global row on this variant); the
two open questions are text only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_tree familyGoal` of the old engine,
-- by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_tree : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_tree familyGoal false parts_tree

/-- The team belongs to the instance. -/
theorem model_tree_teamAt (u : model_tree.Algo) (w : model_tree.World) :
    model_tree.teamAt u w = model_tree.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
