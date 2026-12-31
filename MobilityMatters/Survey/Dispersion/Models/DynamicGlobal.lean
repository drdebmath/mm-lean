module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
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
# The model of the variant `dynamic_global` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Dynamic graphs with global communication" of
the family `dispersion`, as the survey records them: `communication = global`,
`count = k-le-n`, `direction = undirected`, `dynamics = 1-interval`,
`faults = none`, `ids = unique`, `timing = sync`. The axes the variant does
not record are the defaults of the family. The **fault budget** of the variant
is `f = 0`: the number of agents that may misbehave is a parameter of the
variant and not of the instance. -/
def axes_dynamic_global : GraphAgentAxes where
  dynamics := .oneInterval
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .global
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

/-- The **meanings of the assumptions** of the variant "Dynamic graphs with
global communication" of the family `dispersion`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_dynamic_global : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Global.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Dynamic graphs with global communication" of
the family `dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 206, ruling of 19 Nov 2026): [Kshemkalyani2020Dynamic] §II pp. 3-4, Thm 3
p. 5, Thm 4 p. 10; [Saxena2025PathConnected] p. 3, p. 8, Thm 7.1 p. 22;
[Saxena2025Balanced] §2, Def 1 p. 3, Def 3 p. 4, Thm 7.2 p. 29.

Graphs: a fixed node set, edges changing every round, connected in every
round: round graphs G t ⊆ footprint H, each connected
(`Dynamics.OneInterval`). The sources relabel the ports every round
([Kshemkalyani2020Dynamic] p. 3, [Saxena2025PathConnected] p. 8); the engine
keeps the footprint's port labelling (engine finding GA-cap-ports, #205 YM1,
#206 N1): upper bounds stay valid, and the two lower rows do not use
relabelling. T-path connectivity ([Saxena2025PathConnected]) and ℓ-bounded
connectivity ([Saxena2025Balanced]) have no reading of their own: the
[Saxena2025PathConnected] row is its case T = 1, and [Saxena2025Balanced]'s
class is contained in this one.

Capabilities: global communication and 1-neighbourhood knowledge are read
through the DYN_CAPS literal (sensing, hop1, global); the view is a superset
of the sources' (E4); hop1 shows the neighbours' lights.

Agents: IDs [1, k] read as labels {0, …, k-1}, identifier counted (clog2 k
unless the program is label-blind). Synchronous CCM, all active: IsFSync (the
start delay is inert). Arbitrary start, k ≤ n, anonymous memoryless nodes.

Goal: dispersed from some round on; the time is a stabilisation time, equal to
[Kshemkalyani2020Dynamic]'s stop round (global communication detects
dispersion, p. 9). The goal is hard-coded by composeCap (`goal u w :=
capTask`; parts.goal unread); with no faults it equals the family goal.
Memory: bits kept between rounds (state, data, entry) plus the identifier. The
open questions are text only. -/
noncomputable def model_dynamic_global : Model :=
  Assemble.GraphAgents.Compose.composeCap MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Dynamics.OneInterval.reading parts_dynamic_global { sensing := true, hop1 := true, global := true } true axes_dynamic_global familyGoal

/-- The team belongs to the instance. -/
theorem model_dynamic_global_teamAt (u : model_dynamic_global.Algo) (w : model_dynamic_global.World) :
    model_dynamic_global.teamAt u w = model_dynamic_global.team w := by
  rfl

end MobilityMatters.Survey.Dispersion.Models
