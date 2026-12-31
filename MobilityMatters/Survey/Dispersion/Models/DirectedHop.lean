module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop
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
# The model of the variant `directed_hop` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Directed graphs, 1-hop communication" of the
family `dispersion`, as the survey records them: `communication = h-hop`,
`count = k-le-n`, `direction = directed`, `dynamics = static`,
`faults = none`, `ids = unique`, `timing = sync`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_directed_hop : GraphAgentAxes where
  dynamics := .static
  direction := .directed
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .hHop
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

/-- The **meanings of the assumptions** of the variant "Directed graphs, 1-hop
communication" of the family `dispersion`: sixteen recorded meanings and the
family goal; only communication.hHop is read by the directed model, whose
remaining conditions are fixed in DirectedCore (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_directed_hop : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.HHop.meaning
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

/-- The **model** of the variant "Directed graphs, 1-hop communication" of the
family `dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Italiano2022Directed] (1-hop model) and their Lean
reading** (hub task 205, ruling of 19 Nov 2026): §2 pp. 3-4, Thm 1(c) p. 2,
Thms 2-6 pp. 4-5, Alg. 3 and Thm 8 pp. 13-14.

Graph and agents as for `directed` (strongly connected, out-ports only, labels
[0, k + k²), no n, k or Δ known): FAITHFUL. Goal: DispersedAt, exactly
[Italiano2022Directed] Def. 1 p. 4 (stabilisation). degree = Δ_out, diameter =
the directed diameter.

1-hop view: out-neighbours only (DirectedCore `hop` ):
[Italiano2022Directed]'s 1-hop model is symmetric, and Algorithm 3 Stage 1
needs in-neighbour visibility, so it is inexpressible (task 3, DirectedBFS
round_blind; engine finding GA-dir-in). A request-side BFS meets the Thm 1(c)
bound (DirectedBFS, task 3).

Identifier: always charged clog2(k + k²), with no label-blind exemption
(identifier-charge finding, directed amendment, DM8); the Ω(log k) row holds
by the charge. The write into a co-located robot's memory (p. 4) is not
modelled (finding N1, constant factor). -/
noncomputable def model_directed_hop : Model :=
  Assemble.DirectedAgents.composeDirected axes_directed_hop familyGoal parts_directed_hop.communication

/-- The team belongs to the instance. -/
theorem model_directed_hop_teamAt (u : model_directed_hop.Algo) (w : model_directed_hop.World) :
    model_directed_hop.teamAt u w = model_directed_hop.team w := by
  rfl

end MobilityMatters.Survey.Dispersion.Models
