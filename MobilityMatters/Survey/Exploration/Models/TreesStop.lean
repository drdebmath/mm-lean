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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Exploration.Models.Common

@[expose] public section

/-!
# The model of the variant `trees_stop` of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Trees, exploration with stop" of the family
`exploration`, as the survey records them: `direction = undirected`,
`dynamics = static`, `termination = stop`, `topology = tree`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_trees_stop : GraphAgentAxes where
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
  termination := .stop
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Trees, exploration
with stop" of the family `exploration`: one value file per assumption the
engine reads, and the goal of the family (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_trees_stop : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal.meaning

/-- The **model** of the variant "Trees, exploration with stop" of the family
`exploration`: a lone agent visits every node, and stops, returns, or keeps
going ([Fraigniaud2005Automaton]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Diks2004Tree] and [Ambuhl2011Tree] and their Lean
reading** (hub task 239, ruling of 22 Nov 2026). The model is KEPT.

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

Result ([Ambuhl2011Tree] p. 17:4: "also the best known, with respect to the
size of the memory used, for the model with stop"): exploration with return
implies stop (`Problems.ExploreReturn.stop`). FAITHFUL.

Lower bound ([Diks2004Tree] Thm 3.2, p. 593: "A robot which can explore with
stop any n-node tree of maximum degree 3 must have Ω(log log log n)-bit
memory"): the class is `M.degree w ≤ 3` (`INSTANCE_CLASS`), PROVED over this
model by a one-run adaptation of the construction
(`Survey/Exploration/DiksLower.lean`). Over all trees the stars alone force
`⌊log₂ Δ⌋` bits (`TreeDiks.star_bits_ge_stop`,
`TreeDiks.trees_stop_all_trees_lower` ).

Open question ([Diks2004Tree] Section 5, p. 597: "can we perform exploration
with stop using strictly less memory space than exploration with return?";
[Ambuhl2011Tree] p. 17:4: close the gap between Ω(log log log n) and O(log
n)): stated on the class of the lower-bound row, trees of maximum degree at
most 3 (`OPEN_STATED`): some algorithm admitted on such trees of every size
solves all of them with `bits = o(log n)`. Over all trees the answer is no, in
the source as in the model: the stars need `⌊log₂ Δ⌋` bits ([Diks2004Tree]
Prop 2.1, p. 590; `TreeDiks.star_bits_ge_stop` ). Memory is counted per run
(E6), so the answer in the model could differ from the answer in the source's
model.

Sanity (machine-checked): STACK-OF-PORTS solves every admitted tree
(`TreeDiks.trees_stop_solver`); the idle algorithm of one agent never leaves
its start node (`idle_position_const`), so it fails on the admitted two-node
star `starInst 1` (scratch check of hub task 239,
`ownscratch/lane2/T239Sanity.lean`, `T239.trees_stop_not_every`, not a library
theorem). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_trees_stop familyGoal true` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_trees_stop : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_trees_stop familyGoal true parts_trees_stop

end MobilityMatters.Survey.Exploration.Models
