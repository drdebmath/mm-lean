module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Homonymous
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
public import MobilityMatters.Assemble.GraphAgents.AdviceLabelMeasure
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.GatheringGraphs.Models.Common

@[expose] public section

/-!
# The model of the variant `homonymous` of the family `gathering-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Homonymous agents" of the family
`gathering-graphs`, as the survey records them: `direction = undirected`,
`dynamics = static`, `faults = none`, `ids = homonymous`, `timing = sync`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_homonymous : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .homonymous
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
  -- the label space: Devismes2026Homonymous p.2: "a label ℓX corresponding to a positive
  -- integer"; labels may repeat, no bound on their range
  labelSpace := .any

/-- The **meanings of the assumptions** of the variant "Homonymous agents" of
the family `gathering-graphs`: one value file per assumption the engine reads,
and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_homonymous : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Homonymous.meaning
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

/-- The **model** of the variant "Homonymous agents" of the family
`gathering-graphs`: the good agents of the team meet on one node
([Dieudonne2016Anonymous]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Devismes2026Homonymous] and their Lean reading** (hub
tasks 265 and 1645): sect. 1.2 pp. 2-4, k >= 2 agents on distinct nodes with
positive integer labels (repetitions allowed), memory exchange at meetings,
delayed wake-up or wake-up at the first visit, and a common binary advice
string; completion is declared simultaneously. Thm 3.1 (p. 10) characterizes
gatherability by gcd of the label multiplicities equal to 1. Thm 4.1 (p. 37)
gives time polynomial in n and the bit length of the smallest label, using the
binary representation of ceil(log log(mu + 1)) as advice (mu is the largest
multiplicity).

**Advice and labels in Lean** (hub task 1645): agents have positive labels
from an unbounded range and receive the same binary advice. The oracle reads
the world, while wake-up rounds would belong to a run. The gcd condition is
available as an instance quantity; the model does not impose it. Meeting
exchange, wake-on-visit and declaration remain outside this model.

**Lean reading** (hub task 265, ruling of 23 Nov 2026): a static, undirected,
arbitrary, finite connected port graph with anonymous nodes and no node
memory; deterministic fault-free agents on distinct nodes (`initial :=
.dispersed`), any team size, FSYNC (`timing := .sync`), no direct
communication or size knowledge. `communication := .none` suppresses peer
lights but keeps the exact local occupancy count (GA-silent-count).
`start := .delay` supplies no dormant agent and no wake-on-visit: every agent
acts from round 0 (`IsFSync`). `termination := .return_` selects the goal
`Gathers` of the family: one round in which all good agents share a node; the
meeting may be followed by separation, and there is no detection, no halting
and no declaration (the stronger staying and declaring predicates of
`Survey/GatheringGraphs/Goal.lean` are not selected). The time is the first
round that meets the goal.

**Sanity facts** (argued by definitions, not compiled theorems): on the path
0-1-2 with two agents at 0 and 1, the uniform one-state rule "at degree 1 take
port 0, otherwise wait" gathers both at node 1 after one round, so some
algorithm meets the goal on an admitted instance; on the same instance the
rule "always wait" keeps them at 0 and 1 forever, so not every algorithm does.

Rows: the result is NOT STATED (`RESULT_NOT_STATED`); the team and time
optimality cells are metadata only. -/
-- Composed from the files of the variant's own assumptions; the agents get a
-- common advice string from an oracle (`Model.withAdvice`,
-- [Devismes2026Homonymous] p.3) and carry positive labels from an unbounded
-- range (`composeArbitraryT`), hub task #1645.
noncomputable def model_homonymous : Model :=
  MobilityMatters.Formalization.Model.withAdvice
    (MobilityMatters.Assemble.GraphAgents.AdviceLabelMeasure.composeArbitraryT
      axes_homonymous familyGoal false parts_homonymous)

/-- The team belongs to the instance. -/
theorem model_homonymous_teamAt (u : model_homonymous.Algo) (w : model_homonymous.World) :
    model_homonymous.teamAt u w = model_homonymous.team w := by
  rfl

end MobilityMatters.Survey.GatheringGraphs.Models
