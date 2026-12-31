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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.KEqN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollaborativeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `anonymous_n_agents` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Anonymous graphs with $k = n$ agents" of the
family `collaborative-exploration`, as the survey records them:
`communication = local`, `connectivity = free`, `direction = undirected`,
`dynamics = static`, `team = k-eq-n`, `timing = sync`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
def axes_anonymous_n_agents : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .local
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .rooted
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .kEqN
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide
  -- the label space: Kshemkalyani2025Almost: "We assume that ai.ID ∈ [1, k^O(1)]", and "at
  -- least one agent needs Ω(log k) bits to store its unique ID" (counted; the model takes the
  -- exponent 2); Augustine2018Tradeoffs: "Each robot has a unique label taken from the range
  -- [1, c log n]"
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "Anonymous graphs with
$k = n$ agents" of the family `collaborative-exploration`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_anonymous_n_agents : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Rooted.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.KEqN.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The **model** of the variant "Anonymous graphs with $k = n$ agents" of the
family `collaborative-exploration`: a team of agents visits every node of the
graph ([Fraigniaud2006Collective]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Augustine2018Tradeoffs] and [Kshemkalyani2025Almost] and
their Lean reading** (hub task 180, ruling of 19 Nov 2026).

Graph: connected undirected port-labelled, anonymous nodes, no node memory
(Aug18 §2.1 p.4, K25 §2 p.3): `nodeIds := .anonymous`, `nodeMemory := .none`.
Start: all agents at one node (rooted): `initial := .rooted`. Team: k = n:
`team := .kEqN`.

Knowledge: Aug18 p.4 "Robots only know the values of n and m"; the model has
`knowledge := .none`. Alg. 2 uses m only to stop ("for rnd cntr ← 1, 2m"), and
the goal needs no stop, so the rows stay provable (argued, not checked). The
program is given D ≥ Δ (engine finding D-bound), which the sources do not give
(Aug18 p.4).

Labels: K25 p.3 "ai.ID ∈ [1, k^O(1)]", Aug18 "[1, c log n]":
`labelSpace := .powTeam 2` (labels < k + k², identifier counted, only c = 2).
Communication: co-located agents read each other's light (engine E4); K25's
write into a co-located agent's memory is not modelled (no-write finding), a
constant factor.

Time: rounds (`timing := .sync`, start delay inert), measured to the first
round at which every node is visited; the sources bound dispersion /
termination, a later event. Termination `.return_` is inert (the goal does not
read it). Memory: with k = n, any Ω(log n) memory bound holds by the
identifier charge alone (E7); a tight memory row would have to say so. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTSpace axes_anonymous_n_agents familyGoal` of the
-- old engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_anonymous_n_agents : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTSpace axes_anonymous_n_agents familyGoal false parts_anonymous_n_agents

/-- The team belongs to the instance. -/
theorem model_anonymous_n_agents_teamAt (u : model_anonymous_n_agents.Algo) (w : model_anonymous_n_agents.World) :
    model_anonymous_n_agents.teamAt u w = model_anonymous_n_agents.team w := by
  rfl

end MobilityMatters.Survey.CollaborativeExploration.Models
