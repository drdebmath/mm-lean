module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Directed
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
# The model of the variant `directed_labelled` of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Directed graphs with labelled nodes" of the
family `exploration`, as the survey records them: `direction = directed`,
`dynamics = static`, `node-ids = labelled`, `termination = stop`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_directed_labelled : GraphAgentAxes where
  dynamics := .static
  direction := .directed
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .strongByzantine
  communication := .none
  timing := .async
  nodeMemory := .none
  nodeIds := .labelled
  topology := .arbitrary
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

/-- The **meanings of the assumptions** of the variant "Directed graphs with
labelled nodes" of the family `exploration`: one value file per assumption the
engine reads, and the goal of the family (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_directed_labelled : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Directed.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Exploration.Goal.meaning

/-- The **model** of the variant "Directed graphs with labelled nodes" of the
family `exploration`: a lone agent visits every node, and stops, returns, or
keeps going ([Fraigniaud2005Automaton]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Deng1999Exploring], [Albers2000Exploring] and
[Fleischer2005Exploring] and their Lean reading** (hub task 233, ruling of 20
Nov 2026). The model is KEPT, but its three result rows are NOT STATED
(`RESULT_NOT_STATED`).

Graph (DL-G, engine finding GA-bidirected): the sources explore a strongly
connected digraph whose arcs are traversed "only from tail to head"
([Fleischer2005Exploring] p. 12; [Deng1999Exploring] p. 266;
[Albers2000Exploring] p. 1164). The composed engine has only BIDIRECTED port
graphs: `compat` reads a SimpleGraph (`Assemble/GraphAgents/Core.lean` l.
1020-1026), every port has a reverse (`rev_spec`, `Graphs/AgentsRound.lean` l.
113-117) and the view gives it (`arrival`, finding E4); `DirectedCore.lean` l.
5-8 records the same. So every admitted instance is Eulerian (deficiency 0),
the agent can walk any arc backwards, and the guard
`direction.isUndirected → symmetric` (`Compose.lean` l. 164) is inert. A
directed exploration builder is planned (hub task 393).

Knowledge and view (DL-M1): labelled nodes, out-degree seen, n, m and the
deficiency unknown, deterministic ([Deng1999Exploring] p. 265;
[Fleischer2005Exploring] p. 12 "We do not know n, m, d"); the engine shows the
node label and the degree, gives the program the adversary's bound D (engine
finding D-vs-Delta), and the reverse ports (DL-G).

Memory (DL-M2): unbounded ("an unbounded amount of memory to record the
partial map", [Deng1999Exploring] p. 267); the register is bounded per
instance only (`RegBoundedOn`).

Agents, faults, timing (DL-M3): one agent (the goal forces team 1); the fault,
timing, start and communication axes are inert for one agent (one-agent axes
finding, hub task 124; A1). Time = activations of the lone agent (moves plus
idle activations); the sources count edge traversals ([Deng1999Exploring] p.
266).

Goal (DL-M4): the Lean goal covers every NODE and then halts
(`Problems/Exploration.lean` l. 22, 25, 36: `ExploreStop`, read by
`Survey/Exploration/Goal.lean` ); the sources cover every EDGE
([Deng1999Exploring] p. 266; [Albers2000Exploring] p. 1164;
[Fleischer2005Exploring] p. 11), without return. Upper rows would transfer
(edge cover implies node cover, and the algorithms know when they finish);
lower rows would not.

Measures (DL-M5): the deficiency d (the survey's φ) is not a model quantity
(`Compose.lean` l. 103-106), so the time rows and the Ω(φ²m) lower bound
cannot be stated even over a faithful digraph model without a deficiency
measure. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_directed_labelled familyGoal true` of the
-- old engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_directed_labelled : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_directed_labelled familyGoal true parts_directed_labelled

end MobilityMatters.Survey.Exploration.Models
