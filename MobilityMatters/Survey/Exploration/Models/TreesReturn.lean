module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Exploration.Models.Common

@[expose] public section

/-!
# The model of the variant `trees_return` of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Trees, exploration with return" of the family
`exploration`, as the survey records them: `direction = undirected`,
`dynamics = static`, `topology = tree`. The axes the variant does not record
are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_trees_return : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .strongByzantine
  communication := .none
  timing := .async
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

/-- The **meanings of the assumptions** of the variant "Trees, exploration
with return" of the family `exploration`: one value file per assumption the
engine reads, and the goal of the family (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_trees_return : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal.meaning

/-- The **model** of the variant "Trees, exploration with return" of the
family `exploration`: a lone agent visits every node, and stops, returns, or
keeps going ([Fraigniaud2005Automaton]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Diks2004Tree] and [Ambuhl2011Tree] and their Lean
reading** (hub task 239, ruling of 22 Nov 2026). The model is KEPT. The result
rows read `size` only, so finding D-vs-Delta does not affect them.

Graph: a port-labelled anonymous tree, undirected, ports 0..deg-1 chosen by
the adversary (`Topology/Tree.lean`, `IsTreeTopology` ); [Diks2004Tree] p. 590
("edges incident to a node v have distinct labels 1..d"), [Ambuhl2011Tree] p.
17:5. FAITHFUL.

Agent: one deterministic agent; `graphTask` is met only by a team of one
(one-agent axes finding, hub task 124), so `timing = async`, `f = 0` strong
Byzantine, start delay and no communication are inert (finding A1). The
adversary picks the start node (`initial = arbitrary`): [Diks2004Tree] p. 590
("starting at any node"), [Ambuhl2011Tree] p. 17:5 ("from any starting node
r"). FAITHFUL.

Memory (engine finding E6): `bits` = clog2 of the (state, data, entry port)
triples used in the runs of THIS instance, plus register bits; an instance
includes its start node, so memory is counted per run, not per robot.
[Diks2004Tree] p. 590 counts the robot's states ("a k-bit memory ... K = 2^k
states"), with the entry port and degree as input symbols; [Ambuhl2011Tree] p.
17:5 stores the entry port in memory, as the engine does. The Θ bounds hold in
both accountings, but the lower-bound proofs do not transfer between them: the
Lean lower bounds are new one-run arguments (stars, paths, DiksLower),
declared deviations.

Goal (`Survey/Exploration/Goal.lean`): perpetual = `CoversBy`, stop =
`CoversBy ∧ HaltsAt`, return = also back at the start node. The sources
traverse every EDGE (p. 590); on a tree every edge is crossed when every node
is visited from the start, so node cover = edge cover. `HaltsAt` is about the
position (the agent never moves again), where the source has a final state:
weaker for the upper rows, stronger for the lower rows. FAITHFUL. Time is read
by no row (time optimality `unknown`, no declaration).

Results: [Diks2004Tree] Thm 4.3 (p. 596, EXPLORE, "O(log² n) bits") and
[Ambuhl2011Tree] (p. 17:2, "O(log n)-bit memory for all n-node trees"; labels
from `[D]`, `D = O(n)`, p. 17:5; the engine's labels 0..deg-1 are a special
case). The counted entry port adds at most `log₂ n` bits. FAITHFUL. The remark
that the algorithm also works with circularly ordered ports (Section 5 of
[Ambuhl2011Tree]) is not stated; the engine's labelled ports are the stronger
model.

Lower bound ([Diks2004Tree] Thm 4.1, p. 594: "Let T be any tree of size n. A
robot which can explore with return the tree T must have Ω(log n)-bit
memory"). The row states the bound on SOME admitted tree of every size
(`NeedsOmega`), PROVED on the path started at its middle
(`TreeDiks.path_bits_ge`). The survey's precondition "every n-node tree" is
NOT STATED: the source's pigeonhole runs across start nodes, i.e. across
different instances, which the per-run measure (finding E6) does not allow,
and read per run, "every tree, every start" is false (an algorithm can first
walk from a leaf start to a leaf and back with O(1) memory values). The
faithful per-tree reading, "for every tree some start needs c·log n bits",
needs a new claim shape and is not stated.

The survey's further precondition "holds even if the agent knows the tree up
to its start node" is not in the row. `TreeDiks.path_bits_ge` has it for paths
only: it assumes only that the algorithm solves the one path instance started
at the middle, so it holds for a robot built for that path.

Sanity (machine-checked): STACK-OF-PORTS solves every admitted tree
(`TreeDiks.trees_return_solver`); the idle algorithm of one agent never leaves
its start node (`idle_position_const`), so it fails on the admitted three-node
path `pathInst 1` (scratch check of hub task 239,
`ownscratch/lane2/T239Sanity.lean`, `T239.trees_return_not_every`, not a
library theorem). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_trees_return familyGoal true` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_trees_return : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_trees_return familyGoal true parts_trees_return

end MobilityMatters.Survey.Exploration.Models
