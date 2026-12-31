module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Perpetual
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Exploration.Models.Common

@[expose] public section

/-!
# The model of the variant `perpetual` of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Arbitrary graphs, perpetual exploration" of
the family `exploration`, as the survey records them:
`direction = undirected`, `dynamics = static`, `termination = perpetual`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_perpetual : GraphAgentAxes where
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
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .perpetual
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Arbitrary graphs,
perpetual exploration" of the family `exploration`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_perpetual : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Perpetual.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal.meaning

/-- The **model** of the variant "Arbitrary graphs, perpetual exploration" of
the family `exploration`: a lone agent visits every node, and stops, returns,
or keeps going ([Fraigniaud2005Automaton]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Fraigniaud2005Automaton] and their Lean reading** (hub
task 237, rulings of 22 Nov 2026; journal version
papers/Fraigniaud2005Automaton.pdf, whose numbering the survey uses). The
model is KEPT. Its three rows are PROVED over this model
(`Survey/Exploration/IncDFS/Upper.lean`, `IncDFS/Lower.lean` ); the result row
and the lower-bound row are each weaker than the source in one respect, stated
below.

Agent: a deterministic finite Moore automaton whose input at a node is the
entry port and the degree; "a K-state robot (hence with ⌈log K⌉ memory bits)";
nodes unlabelled, port numbering local. The engine: an algorithm fixes its
team size and is admitted on the instances of that team, and `graphTask` is
met only by a team of one agent (anonymous, `f = 0`, `timing = async`, start
delay: inert for one agent, finding A1); memory `instanceBits` = clog2 of the
used (state, data, entry) triples plus register bits, so the entry port is
stored memory (finding E6), counted until coverage (`memoryHorizon`; by
Theorem 8 of the source the states used over all time are unbounded). The view
also shows the degree and the reverse ports of incident edges (finding E4),
and the program receives the adversary's bound D ≥ Δ (finding D-vs-Delta): the
rows read that bound, not Δ, so the upper row (Cor. 7, O(D log d)) is weaker
than the source's.

Graph: the source admits self-loops and parallel edges; the engine's graphs
are simple, connected, finite (`GraphAgentInstance` on `Fin n` ). Goal: the
source's perpetual exploration traverses every EDGE ("the robot has to
traverse all edges of the graph but is not required to stop");
`termination = perpetual` is read as `Problems.ExplorePerpetual` (every NODE
is visited). Edge cover implies node cover, so the upper row transfers
(`IncDFS.dfs_solves`: Increasing-DFS as a register program).

Lower bound (Thm 4, Cor. 5) and memory optimality: PROVED over this model by
another construction than the source's. The trap of Thm 4 has multiple edges
and padding edges "labeled locally arbitrarily" and defeats edge exploration;
it is not transferred. `IncDFS.Lower` uses the cube-connected cycles CCC(2m)
(simple, Δ = 3, n = 2m·2^(2m) nodes, 2m ≤ diameter ≤ 8m), on which every node
shows the same view in the engine, reverse ports included: the (state, light)
sequence of a silent program is the same on every CCC, a repetition makes a
large CCC a trap for the node goal (`no_rep`), so a solver of every admitted
instance uses at least 2m bits until coverage (`ccc_bits_ge`).

Weaker than Cor. 5 in the degree: the source's bound is for every degree ("for
any d ≥ 3 and any D, a robot requires Ω(D log d) memory bits to explore all
graphs of maximum degree d and diameter D", p. 4), while the row's shape
`NeedsOmega` is the worst-case one (admitted instances of every size on which
the bound is at most c·bits + c, `Formalization/Framework/Omega.lean` ) and
the witnesses all have Δ = 3, where log₂ Δ = 1. The proved row is Ω(D) bits on
cubic graphs and shows no dependence on Δ. The row is not restated; a bound
for every Δ ≥ 3 is a separate theorem, not proved.

Sanity (machine-checked): the Increasing-DFS algorithm solves every instance
it is admitted on (`IncDFS.dfs_solves`), CCC(2m) among them
(`CCC.cccInst_ok`); the idle algorithm of one agent fails on some admitted CCC
(from `Lower.ccc_explores` and `Lower.U_inj`; scratch check of hub task 237,
`ownscratch/T237/Sanity.lean`, not a library theorem). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_perpetual familyGoal true` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_perpetual : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_perpetual familyGoal true parts_perpetual

end MobilityMatters.Survey.Exploration.Models
