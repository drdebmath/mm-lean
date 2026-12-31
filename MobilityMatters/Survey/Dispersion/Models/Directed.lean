module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Directed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal
public import MobilityMatters.Assemble.GraphAgents.Directed
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# The model of the variant `directed` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Directed graphs" of the family `dispersion`,
as the survey records them: `communication = local`, `count = k-le-n`,
`direction = directed`, `dynamics = static`, `faults = none`, `ids = unique`,
`timing = sync`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_directed : GraphAgentAxes where
  dynamics := .static
  direction := .directed
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .local
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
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

/-- The **meanings of the assumptions** of the variant "Directed graphs" of
the family `dispersion`: sixteen recorded meanings and the family goal; only
communication.hHop is read by the directed model, whose remaining conditions
are fixed in DirectedCore (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_directed : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Directed.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Directed graphs" of the family `dispersion`:
the agents disperse: no node hosts two of them ([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Italiano2022Directed] and their Lean reading** (hub task
204, ruling of 19 Nov 2026; JPDC 204 (2025) 105139, PDF pages): §2 pp. 3-4,
Thm 1 p. 2, Thms 2-6 pp. 4-5, Cor 2 p. 5.

Graph: an anonymous port-labelled digraph with out-ports only, strongly
connected (DirectedCore.lean InstanceOk); [Italiano2022Directed] §2 p. 3, Thm
1 p. 2. `DiGraph` admits self-loops and parallel arcs, while the paper's G =
(V, E) reads as simple: the upper rows quantify over more instances
(stronger), and lower-bound witnesses are simple.

Agents: k ≤ n, injective labels in [0, k + k²) for the paper's [1, k^O(1)] (p.
3): narrower for c > 2, so upper rows are easier (as #198). The program sees
outDeg, its own label and memory and the co-located (label, memory) pairs; no
n, k or Δ (Thm 1 needs none).

Inert axes and goal: composeDirected reads only communication.hHop; start =
delay, termination = return_ and the knowledge, team and graph-size defaults
are inert. composeDirected ignores familyGoal: DispersedAt is hard-coded
(Directed.lean:13-14), distinct nodes and nobody moves again, exactly
[Italiano2022Directed] Def 1 p. 3 (stabilisation; the Thm 1 algorithms "cannot
terminate", p. 2).

Communication: local, one Look per round (E3). The write into a co-located
robot's memory (p. 4, Move (iii)) is not modelled (finding N1, #271); here at
zero cost: co-located agents see the same outDeg and the same multiset of
(label, memory), so the stayer rebuilds the departer's write in the same round
(hop = []).

Measures and memory: degree = Δ_out, diameter = the largest directed distance,
edges = arcs. dBits = (least B with MemBound, else 0) + clog2(k + k²): the
identifier is charged for every program, with no label-blind exemption
(identifier-charge finding, #205 DM8), so the Ω(log k) row holds by the
charge. Engine finding GA-dir-mem: Solves has no register guard, so a solver
padded with a growing counter is charged only the identifier, and the memory
slots of upper rows carry no content. The PROVED rows stand: rotorProg has a
real MemBound (DirectedRows:648). No faults (f = 0). -/
noncomputable def model_directed : Model :=
  Assemble.DirectedAgents.composeDirected axes_directed familyGoal parts_directed.communication

/-- The team belongs to the instance. -/
theorem model_directed_teamAt (u : model_directed.Algo) (w : model_directed.World) :
    model_directed.teamAt u w = model_directed.team w := by
  rfl

end MobilityMatters.Survey.Dispersion.Models
