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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.LeaderElectionAgents.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LeaderElectionAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `no_knowledge` of the family `leader-election-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "No knowledge" of the family
`leader-election-agents`, as the survey records them: `communication = local`,
`direction = undirected`, `dynamics = static`, `ids = unique`,
`timing = sync`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_no_knowledge : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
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
  -- the label space: Kshemkalyani2024AgentLE §1.2: "the agents have unique IDs in the range
  -- [1, n^O(1)]" (counted; only the exponent c = 2 is formalised)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "No knowledge" of the
family `leader-election-agents`: one value file per assumption the engine
reads, and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_no_knowledge : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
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
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.LeaderElectionAgents.Goal.meaning

/-- The **model** of the variant "No knowledge" of the family
`leader-election-agents`: the agents elect exactly one leader, for good from
some round on; in a round the goal is `StableFrom` of the leader flags (hub
task 129) ([Kshemkalyani2024AgentLE]). Declared deviation: the programs are
told the degree bound D and the rows read D, not Δ; start = delay and
termination = return_ are not read.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 129 (17 Nov 2026): the assumptions of
[Kshemkalyani2024AgentLE] and their Lean reading.**

Identifiers: unique, in [1, n^O(1)]; only c = 2 is formalised (`labelSpace :=
.powTeam 2`, D3).

The goal is read in a round (`StableFrom` of the leader flags, D1), so time is
the stabilisation time, not the termination time: upper time rows over this
model are weaker than the paper's termination bounds (D5).

NOT FAITHFUL: the programs are told the degree bound D of the instance (D ≥
Δ), which the sources do not give (D2, declared deviation); rows `_0` -`_2`
read only n and m. known-n-delta: no model; the engine does not give n and Δ
to the program.

**Audit of hub task 271 (18 Nov 2026).** E6: the sources let an agent write
into the memory of a co-located agent before leaving
([Kshemkalyani2024AgentLE] §1.2, [Kshemkalyani2025NearLinear] §2); the engine
shows only the writer's pre-compute light (Graphs/AgentsRound.lean), which
costs at most a constant factor in time (the stayer recomputes the write, or
the writer stays one round).

E7: every algorithm is charged
`labelCharge' (.powTeam 2) w = clog2 (team + labelBound)` bits, so an Ω(log n)
memory lower bound over this model holds by the charge alone, not by the
problem. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTSpace axes_no_knowledge familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_no_knowledge : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTSpace axes_no_knowledge familyGoal false parts_no_knowledge

/-- The team belongs to the instance. -/
theorem model_no_knowledge_teamAt (u : model_no_knowledge.Algo) (w : model_no_knowledge.World) :
    model_no_knowledge.teamAt u w = model_no_knowledge.team w := by
  rfl

end MobilityMatters.Survey.LeaderElectionAgents.Models
