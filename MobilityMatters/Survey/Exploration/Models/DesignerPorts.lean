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
public import MobilityMatters.Assemble.GraphAgents.DesignerPorts
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Exploration.Models.Common

@[expose] public section

/-!
# The model of the variant `designer_ports` of the family `exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Exploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Port numbers chosen by the designer (periodic
exploration)" of the family `exploration`, as the survey records them:
`advice = ports`, `direction = undirected`, `dynamics = static`,
`termination = perpetual`. The axes the variant does not record are the
defaults of the family. The **fault budget** of the variant is `f = 0`: the
number of agents that may misbehave is a parameter of the variant and not of
the instance. -/
def axes_designer_ports : GraphAgentAxes where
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
  advice := .ports
  termination := .perpetual
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Port numbers chosen by
the designer (periodic exploration)" of the family `exploration`: one value
file per assumption the engine reads, and the goal of the family (the split of
the engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_designer_ports : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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

/-- The **model** of the variant "Port numbers chosen by the designer
(periodic exploration)" of the family `exploration`: a lone agent visits every
node, and stops, returns, or keeps going ([Fraigniaud2005Automaton]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Gasieniec2008Periodic], [Czyzowicz2012Periodic] (arXiv)
and [Kosowski2012Decomposition] and their Lean reading** (hub task 232, ruling
of 19 Nov 2026).

Algorithm (M-P1): the pair of a designer port labelling and a Mealy automaton
(`Assemble/GraphAgents/DesignerPorts.lean` l. 70-102): "If the automaton
enters a node v of degree d_v through port i in state s, it switches to state
s′ and exits the node through port i′, where (s′, i′) = f(s, i, d_v)"
([Czyzowicz2012Periodic] p. 2; [Gasieniec2008Periodic] p. 809;
[Kosowski2012Decomposition] §1.1 p. 27). Memory = ⌈log₂ #states⌉ (l. 257): "an
oblivious agent has a single state, or equivalently zero memory bits".

Period (M-P1): the sources' period, the number of edge traversals "between two
consecutive visits of a generic node, in the same state and entering the node
by the same port" ([Gasieniec2008Periodic] abstract p. 808;
[Czyzowicz2012Periodic] p. 3), is EXACTLY the length of the configuration
cycle (node, state, entry port) (`cycleLength`, l. 147-152), maximised over
the start node (`period`, l. 258). (The engine docstring l. 31-32 relates the
per-node wording the other way round; coordinator follow-up.)

Start (M-P2): the model asks for exploration from EVERY start node, in the
initial state, with no entry port (`Explores` l. 156-157; start (v0, init,
none), l. 135-157). [Gasieniec2008Periodic] p. 809 cites Ilcinkas's automaton
as working "independently of its starting position and the initial state"; for
its own Thm 2 the every-start transfer is ARGUED ONLY. [Czyzowicz2012Periodic]
Thm 15 adds a wake-up state for this case (p. 17). [Kosowski2012Decomposition]
starts "by traversing the edge having label 1" (§1.1 p. 27); for the
right-hand rule a cyclic rotation of the ports at a node keeps the cyclic
successor, so port 1 at every node can be put on the exploration cycle and the
bound holds from every start (checked).

One-node graph (M-P3): the cycle has length 1 where the sources count 0 (l.
33-34); harmless, every row's bound is ≥ 1 at n = 1 after truncated
subtraction.

Degree: the engine reads the adversary's bound D (engine finding D-vs-Delta);
no designer-ports row reads the degree.

Axes: the run is the deterministic move sequence of `move`; `timing`, `start`
and `faults` are not read (`admits` = team 1 ∧ `Parts.instanceOk`, which with
one agent forces `goodCount = 1` ).

[Gasieniec2008Periodic] Thm 2 is strict (< 3.75n − 2); the row states the
implied ⌊375n/100⌋ − 2. -/
noncomputable def model_designer_ports : Model :=
  MobilityMatters.Assemble.GraphAgents.DesignerPorts.modelDesignerPorts axes_designer_ports familyGoal parts_designer_ports

end MobilityMatters.Survey.Exploration.Models
