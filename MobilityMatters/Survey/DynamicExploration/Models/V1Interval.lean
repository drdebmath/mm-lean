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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.DynamicExploration.Goal
public import MobilityMatters.Assemble.GraphAgents.DynamicGoal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.DynamicExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `v_1_interval` of the family `dynamic-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.DynamicExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Connected at every step, any graph" of the
family `dynamic-exploration`, as the survey records them:
`direction = undirected`, `dynamics = 1-interval`, `timing = sync`. The axes
the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_v_1_interval : GraphAgentAxes where
  dynamics := .oneInterval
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

/-- The **meanings of the assumptions** of the variant "Connected at every
step, any graph" of the family `dynamic-exploration`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_v_1_interval : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.DynamicExploration.Goal.meaning

/-- The **model** of the variant "Connected at every step, any graph" of the
family `dynamic-exploration`: a team of agents explores the dynamic graph, and
stops or keeps exploring it ([DiLuna2020Dynamic]; [Gotoh2021Dynamic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Dobrev2020Exploration] and their Lean reading** (hub
task 218, ruling of 19 Nov 2026): Thms 1-3 pp. 148-158.

Every round is a connected spanning subgraph of the footprint. The adversary
chooses the round graphs and one winner per requested outgoing port, before
testing edge presence. Opposite directions use distinct ports. Agents observe
collision loss, an absent edge, or arrival with the entry port, on their next
activation. The edge measure counts footprint edges.

Deviation (GA-ports): the footprint has adversarial ports without sense of
direction. This strengthens the upper row and weakens the lower row relative
to sense of direction. The model exposes co-location counts (an agent sees how
many agents share its node): R8 (Thm 1) is therefore weaker than the source's
statement for silent agents, while Thm 2 (R10) already allows counts. R8 uses
arbitrary starts and R10 is restricted to the rooted initial class. R9 is not
stated: it uses vertex-based decisions and known n.

`termination := .return_` reads the plain goal (every vertex visited;
`Termination/Return.lean` ); knowledge none (FAITHFUL for Thms 1-2); anonymous
agents FAITHFUL (hub task 383 review, indep-383.md F2/F4). -/
noncomputable def model_v_1_interval : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeUDynGoalC axes_v_1_interval familyGoal
    (MobilityMatters.Assemble.GraphAgents.Compose.dynamicsReading .oneInterval) parts_v_1_interval MobilityMatters.Assemble.GraphAgents.Compose.DynGoal.exploration

/-- The team belongs to the instance. -/
theorem model_v_1_interval_teamAt (u : model_v_1_interval.Algo) (w : model_v_1_interval.World) :
    model_v_1_interval.teamAt u w = model_v_1_interval.team w := by
  rfl

end MobilityMatters.Survey.DynamicExploration.Models
