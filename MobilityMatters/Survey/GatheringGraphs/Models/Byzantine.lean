module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.GatheringGraphs.Models.Common

@[expose] public section

/-!
# The model of the variant `byzantine` of the family `gathering-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Byzantine agents" of the family
`gathering-graphs`, as the survey records them: `direction = undirected`,
`dynamics = static`, `faults = strong-byzantine`, `ids = unique`,
`timing = sync`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 1`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. The
source fixes `communication = local`, which the survey does **not record**
(`GRAPH_SOURCE_AXES`, hub task #100): [Dieudonne2014Mischief] §1.2 and
[Bouchard2016Byzantine] p.3: "When several agents are at the same node in the
same round, they see the labels of the other agents and can exchange all
information they currently have"; [Bouchard2016Byzantine] p.3: "when two
agents are not at the same node in the same round they cannot see or talk to
each other"; [Bouchard2022Polynomial] p.3: they see the label of every
co-located agent "and all information it wants to share". -/
def axes_byzantine : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .strongByzantine
  communication := .local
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
  termination := .stop
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 1
  faultsConsistent := by decide
  -- the label space: provisional: the source's label space was not read yet (12 Nov 2026)
  labelSpace := .any

/-- The **meanings of the assumptions** of the variant "Byzantine agents" of
the family `gathering-graphs`: one value file per assumption the engine reads,
and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_byzantine : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Stop.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GatheringGraphs.Goal.meaning

/-- The **model** of the variant "Byzantine agents" of the family
`gathering-graphs`: the good agents of the team meet on one node
([Dieudonne2016Anonymous]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_byzantine familyGoal` of the old engine, by
-- `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_byzantine : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_byzantine familyGoal false parts_byzantine

/-- The team belongs to the instance. -/
theorem model_byzantine_teamAt (u : model_byzantine.Algo) (w : model_byzantine.World) :
    model_byzantine.teamAt u w = model_byzantine.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.GatheringGraphs.Models
