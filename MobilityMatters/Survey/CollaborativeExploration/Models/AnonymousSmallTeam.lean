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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollaborativeExploration.Models.Common

@[expose] public section

/-!
# The model of the variant `anonymous_small_team` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Anonymous graphs, a team of constant-memory
agents" of the family `collaborative-exploration`, as the survey records them:
`communication = local`, `connectivity = free`, `direction = undirected`,
`dynamics = static`, `timing = sync`. The axes the variant does not record are
the defaults of the family. The **fault budget** of the variant is `f = 0`:
the number of agents that may misbehave is a parameter of the variant and not
of the instance. -/
def axes_anonymous_small_team : GraphAgentAxes where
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
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide
  -- the label space: Disser2019Pebbles §2.2.3 p.7: k agents A_i with their own transition
  -- functions δ_i : Σ_i × Σ_−i × N × N → Σ_i × (N ∪ {⊥}), and "the overall memory requirement
  -- is Σ log|Σ_i|" (the index i is not counted; labels {0, …, k−1}, no charge)
  labelSpace := .team

/-- The **meanings of the assumptions** of the variant "Anonymous graphs, a
team of constant-memory agents" of the family `collaborative-exploration`: one
value file per assumption the engine reads, and the goal of the family (the
split of the engine by assumption, `scripts/graphagent_assumption_files.json`,
13 Nov 2026). -/
noncomputable def parts_anonymous_small_team : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning

/-- The **model** of the variant "Anonymous graphs, a team of constant-memory
agents" of the family `collaborative-exploration`: a team of agents visits
every node of the graph ([Fraigniaud2006Collective]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Disser2019Pebbles] and their Lean reading** (hub task
180, ruling of 19 Nov 2026).

Graph: connected undirected port-labelled, anonymous nodes (§2.1 p.6):
`nodeIds := .anonymous`. Start: all agents at the start vertex:
`initial := .rooted`. Knowledge: "The agents do not require n as input" (Cor.
10 p.21): `knowledge := .none`. Team: any k ≥ 1 (`team := .any`); the rows
give the team C (log log n + 1).

Agents: distinct automata A_i (§2.2.3 p.7), memory Σ log|Σ_i|:
`labelSpace := .team` (D1: under `.powTeam 2` every algorithm paid clog2 k
bits, which made the upper-bound row false and the lower-bound row vacuous).

D2 (refutation, engine finding E6): Disser's agents read the entry port l as
input, not memory (§2.2.1 p.6; §3 p.10 "(l_i + e_i) mod d_{v_i}"). In the
engine the entry port is program-written memory (`GraphAgentMem.entry`,
counted in `usedMemory` ), and the view gives only the stored entry. On the
star with N leaves rooted at the centre, a team of C (log log N + 1) agents of
at most B bits leaves the centre by at most (log N)^O(1) distinct ports, so
some leaf is never visited: Cor. 10 is false in this model, and its row and
the memory optimality are NOT STATED until a free entry port is modelled
(F-a).

D3 (declared deviation): the engine view adds the reverse ports of all
incident edges (`arrival`) and the co-located lights; the trap construction of
Thms 22-24 (§5) is proved against agents that see (states, d_v, l) only, so
the lower-bound row is STATED ONLY.

Time: rounds, first round at which every node is visited; termination
`.return_` inert. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_anonymous_small_team familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_anonymous_small_team : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_anonymous_small_team familyGoal false parts_anonymous_small_team

/-- The team belongs to the instance. -/
theorem model_anonymous_small_team_teamAt (u : model_anonymous_small_team.Algo) (w : model_anonymous_small_team.World) :
    model_anonymous_small_team.teamAt u w = model_anonymous_small_team.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.CollaborativeExploration.Models
