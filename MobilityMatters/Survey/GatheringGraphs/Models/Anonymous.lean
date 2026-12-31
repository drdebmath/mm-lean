module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.GatheringGraphs.Models.Common

@[expose] public section

/-!
# The model of the variant `anonymous` of the family `gathering-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Anonymous agents" of the family
`gathering-graphs`, as the survey records them: `direction = undirected`,
`dynamics = static`, `faults = none`, `timing = sync`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_anonymous : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .dispersed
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

/-- The **meanings of the assumptions** of the variant "Anonymous agents" of
the family `gathering-graphs`: one value file per assumption the engine reads,
and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_anonymous : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal.meaning

/-- The **model** of the variant "Anonymous agents" of the family
`gathering-graphs`: the good agents of the team meet on one node
([Dieudonne2016Anonymous]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Dieudonne2016Anonymous] and their Lean reading** (hub
task 265): sect. 1 pp. 1-2, at least two identical agents with unlimited
memory on distinct nodes of an unknown graph, full information exchange at
meetings, no detection of edge crossings, adversarial wake-up or wake-up at
the first visit. Thm 3.1 (sect. 3, p. 5): with a common upper bound N on n,
universal gathering with detection of every gatherable configuration
(condition G) in time polynomial in N; Thm 4.1 (sect. 4, p. 15): without N, no
universal algorithm gathers with detection; Thm 4.2 (sect. 4, p. 29): without
N, universal gathering without detection in time polynomial in n. Not in the
model: the gatherable class G, the bound N, meeting exchange, wake-on-visit
and detection.

**Lean reading common to the three variants** (hub task 265, ruling of 23 Nov
2026): a static, undirected, arbitrary, finite connected port graph with
anonymous nodes and no node memory; deterministic fault-free agents on
distinct nodes (`initial := .dispersed`), any team size, FSYNC (`timing :=
.sync`), no communication, knowledge or advice. `communication := .none`
suppresses peer lights but keeps the exact local occupancy count
(GA-silent-count). `start := .delay` supplies no dormant agent and no
wake-on-visit: every agent acts from round 0 (`IsFSync`).
`termination := .return_` selects the goal `Gathers` of the family: one round
in which all good agents share a node; the meeting may be followed by
separation, and there is no detection, no halting and no declaration (the
stronger staying and declaring predicates of
`Survey/GatheringGraphs/Goal.lean` are not selected). The time is the first
round that meets the goal.

**Sanity facts** (argued by definitions, not compiled theorems): on the path
0-1-2 with two agents at 0 and 1, the uniform one-state rule "at degree 1 take
port 0, otherwise wait" gathers both at node 1 after one round, so some
algorithm meets the goal on an admitted instance; on the same instance the
rule "always wait" keeps them at 0 and 1 forever, so not every algorithm does.

Rows: the result and the lower bound are NOT STATED (`RESULT_NOT_STATED`, the
survey row merges two regimes); the team and time optimality cells are
metadata only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_anonymous familyGoal` of the old engine, by
-- `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_anonymous : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_anonymous familyGoal false parts_anonymous

/-- The team belongs to the instance. -/
theorem model_anonymous_teamAt (u : model_anonymous.Algo) (w : model_anonymous.World) :
    model_anonymous.teamAt u w = model_anonymous.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.GatheringGraphs.Models
