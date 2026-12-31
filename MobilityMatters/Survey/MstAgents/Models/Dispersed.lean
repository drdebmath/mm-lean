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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MstAgents.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MstAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `dispersed` of the family `mst-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MstAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Dispersed start" of the family `mst-agents`,
as the survey records them: `communication = local`, `direction = undirected`,
`dynamics = static`, `ids = unique`, `initial = dispersed`, `timing = sync`.
The axes the variant does not record are the defaults of the family. The
**fault budget** of the variant is `f = 0`: the number of agents that may
misbehave is a parameter of the variant and not of the instance. -/
def axes_dispersed : GraphAgentAxes where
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
  -- the label space: Kshemkalyani2024AgentLE §1.2 p. 3: unique IDs "in the range [1, n^O(1)]";
  -- Chand2025Trees §2 p. 4: unique ID in [0, n^c]; Kshemkalyani2025NearLinear p. 1: distinct
  -- O(log n)-bit identifiers (counted; only the exponent c = 2 is formalised)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "Dispersed start" of
the family `mst-agents`: one value file per assumption the engine reads, and
the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_dispersed : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Dispersed.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MstAgents.Goal.meaning

/-- The **model** of the variant "Dispersed start" of the family `mst-agents`:
the agents build a minimum spanning tree of the graph ([Chand2025Trees]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 126 (16-18 Nov 2026, APPROVAL #126): the assumptions of
[Kshemkalyani2024AgentLE], [Kshemkalyani2025NearLinear] and [Chand2025Trees]
and their Lean reading.**

Graph: undirected, connected, arbitrary, anonymous nodes (K24 §1.2 p. 3; Chand
§2 p. 4): `topology := .arbitrary`, `direction := .undirected`,
`nodeIds := .anonymous`. Edge weights: the instance carries
`weights : Sym2 (Fin n) → ℝ` (unconstrained; Chand p. 4: positive, at most
O(n^c), distinct in the weighted case; D3, planned #142).

Agents: k = n with unique identifiers in [1, n^O(1)] (K24 p. 3, footnote 1),
[0, n^c] (Chand p. 4): `ids := .unique`, `labelSpace := .powTeam 2` (only c =
2 is formalised, D5); k = n is a hypothesis of each row (`team = size`).

Time: synchronous rounds with simultaneous wake-up (K24 p. 3; Chand p. 4:
"synchronized to a common clock"): `timing := .sync`; the start delay (`start
:= .delay`) is inert under synchronous timing (the guard reads round 0 only;
D6, no change).

Communication: local, co-located agents only: `communication := .local`.
Knowledge: none (K24 Thm 3, K25 Thm 4.4); Chand Thm 4.6 assumes λ, the largest
identifier, known (D4, not in the model).

Goal: the agents' recognised edges form a minimum spanning tree
(`Specs.IsMST`, any MST, ties allowed), each edge recognised by an agent at
one of its endpoints (`mstAgentsRead`). NOT FAITHFUL (D1, D2): the output
names node indices the anonymous agents cannot know, and the view does not
show the weights of the edges at the agent's node, which the sources' agents
see; so every algorithm fails some admitted instance with team = size ≥ 3. The
rows are NOT STATED until planned hub task 142 (weights in the view, output by
ports, round-indexed goal, weight domain).

Termination and time (D7): `termination := .return_` is not read by the goal,
and `mstAgentsRead` ignores the round, so the time of a solving algorithm
reads 0 today; the round-indexed goal belongs to #142.

Start: one agent per node (K24 configuration D; Chand Thm 4.6):
`initial := .dispersed`. D8: the proof of K24 Thm 3 (p. 21) supports O(Δ log n
+ log² n) bits, the statement (p. 5) says O(log n · min{Δ, log n}); the survey
row follows the statement. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTSpace axes_dispersed familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_dispersed : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTSpace axes_dispersed familyGoal false parts_dispersed

/-- The team belongs to the instance. -/
theorem model_dispersed_teamAt (u : model_dispersed.Algo) (w : model_dispersed.World) :
    model_dispersed.teamAt u w = model_dispersed.team w := by
  rfl

end MobilityMatters.Survey.MstAgents.Models
