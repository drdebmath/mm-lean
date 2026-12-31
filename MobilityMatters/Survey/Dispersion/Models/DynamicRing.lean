module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal
public import MobilityMatters.Assemble.GraphAgents.DynCap
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# The model of the variant `dynamic_ring` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Dynamic rings" of the family `dispersion`, as
the survey records them: `communication = local`, `count = k-le-n`,
`direction = undirected`, `dynamics = 1-interval`, `faults = none`,
`ids = unique`, `timing = sync`, `topology = ring`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_dynamic_ring : GraphAgentAxes where
  dynamics := .oneInterval
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .local
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .ring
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
  -- the label space: Agarwalla2018DynamicRings §2.3 (p. 5): "n robots, each having a unique
  -- label" (no range); Mondal2025DkDDynamicRing §3.1 (p. 5): an Id of "log n bits";
  -- Mondal2025SimulatingChirality §2.1 (p. 4): IDs in [1, n^c]; not charged in memory
  -- (`COUNTED_IDS_EXCLUDED`, hub task 207 M6)
  labelSpace := .any

/-- The **meanings of the assumptions** of the variant "Dynamic rings" of the
family `dispersion`: one value file per assumption the engine reads, and the
goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_dynamic_ring : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Dynamic rings" of the family `dispersion`:
the agents disperse: no node hosts two of them ([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 207, ruling of 19 Nov 2026): [Agarwalla2018DynamicRings] (arXiv
1707.06391v3) §2.2-2.4 pp. 5-6, Thm 2 p. 7; [Mondal2025DkDDynamicRing] (arXiv
2408.12220v1) §3 pp. 4-6, Thm 2 p. 7, Thms 3-4 pp. 19-20;
[Mondal2025SimulatingChirality] (arXiv 2507.14723v1) §2.1 p. 4.

Ring: n anonymous nodes, `topology := .ring` (`IsRing`, connected and
2-regular), `nodeIds := .anonymous`, no node memory. Chirality on every
admitted instance (`PortsChiral`, `chiral := true` ): faithful to
[Agarwalla2018DynamicRings] Thm 2 and [Mondal2025DkDDynamicRing];
[Mondal2025SimulatingChirality]'s agents are achiral (§2.1 p. 4), so its row
is WEAKER than the source (the model gives chirality; proved by
[Agarwalla2018DynamicRings]'s chiral algorithm; the achiral variant is hub
task 361). The ports are fixed on the footprint for every round (graph-agent
finding GA-cap-ports); on a 2-regular footprint with chirality this changes
nothing for the rows.

Dynamics: 1-interval connectivity (`OneInterval.reading`: each round's graph
is a connected spanning subgraph of the ring, i.e. at most one edge is
missing; [Agarwalla2018DynamicRings] §2.2 p. 5, "an adversary chooses at most
one edge of the ring and removes it for that round"); the adversary is
adaptive (the goal quantifies over every admitted run). Vertex permutation
([Agarwalla2018DynamicRings] §2.2 p. 5) is NOT modelled; Thm 2 (both dynamisms
together) implies the 1-interval statement.

Visibility: full (`ring := true`, `sensing := true` ): along the ring every
node's weak multiplicity (0, 1 or at least 2) and the present edges, so the
missing edge is seen ([Agarwalla2018DynamicRings] §2.3 pp. 5-6, "full
visibility"; [Mondal2025DkDDynamicRing] p. 5, "ϕ ≥ n/2 i.e. robots can see all
the nodes"). Strong local multiplicity and the least co-located label come
from the co-located agents' lights (richer than the sources, finding E4).
Communication: local (only co-located agents), `global = false`,
`hop1 = false`; `composeCap` reads the capability literals and not the
communication file (documented limit L3).

Agents: k ≤ n agents (`count := .kLeN`; the rows with k = n read it as the
instance predicate `team = size` ), unique identifiers drawn by the adversary
from any injective labelling (`labelSpace := .any`), NOT charged in memory
(`COUNTED_IDS_EXCLUDED`: [Agarwalla2018DynamicRings] §2.3 p. 5, "Robots do not
require any memory for most algorithms in our paper with the exception of
those presented in Sections 5.1 and 5.3", the achiral ones). Memory: clog2 of
the used (state, data, entry) values plus registers.

Start and time: arbitrary start (`initial := .arbitrary`, which admits the
rooted starts of [Mondal2025DkDDynamicRing]); synchronous rounds (`timing :=
.sync`; the start delay is inert). The upper row of [Mondal2025DkDDynamicRing]
is stated over every start, stronger than the source (rooted), and proved by
[Agarwalla2018DynamicRings]'s algorithm; its lower bound (Thm 2 p. 7) is
stated over the rooted starts with k = n (parameter `instances`,
`INSTANCE_CLASS` ), the source's class of algorithms.

Goal and time measure: the goal is hard-coded by `composeCap` (the dispersion
goal, injective positions frozen from some round on; the `familyGoal` argument
supplies only the assumptions list), the time is the least such round
(stabilisation). The sources' termination ([Mondal2025DkDDynamicRing] Thms
3-4) is not read (graph-agent finding "stabilisation vs termination"); with
full visibility an agent sees the dispersed configuration in the same round,
so the two times differ by at most one. The two open questions
([Agarwalla2018DynamicRings] §7 p. 20, Open Questions 1 and 2) are text only:
the model has no visibility radius and no vertex permutation. -/
noncomputable def model_dynamic_ring : Model :=
  Assemble.GraphAgents.Compose.composeCap MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval.reading parts_dynamic_ring { sensing := true, ring := true, chiral := true } false axes_dynamic_ring familyGoal

/-- The team belongs to the instance. -/
theorem model_dynamic_ring_teamAt (u : model_dynamic_ring.Algo) (w : model_dynamic_ring.World) :
    model_dynamic_ring.teamAt u w = model_dynamic_ring.team w := by
  rfl

end MobilityMatters.Survey.Dispersion.Models
