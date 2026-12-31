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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.BfsAgents.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.BfsAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `dispersed` of the family `bfs-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.BfsAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Dispersed start, root unknown" of the family
`bfs-agents`, as the survey records them: `communication = local`,
`direction = undirected`, `dynamics = static`, `ids = unique`,
`initial = dispersed`, `knowledge = none`, `timing = sync`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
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
  -- the label space: Chand2023Cover §2 p. 4, Chand2026MDS §1.3 p. 3, Chand2025Trees §2 p. 4:
  -- unique IDs in [0, n^c] for a constant c (counted; only c = 2 is formalised)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "Dispersed start, root
unknown" of the family `bfs-agents`: one value file per assumption the engine
reads, and the goal of the family (the split of the engine by assumption,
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
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.BfsAgents.Goal.meaning

/-- The **model** of the variant "Dispersed start, root unknown" of the family
`bfs-agents`: the agents build a BFS tree of the graph, from a root they
choose ([Chand2025Trees]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 127 (17 Nov 2026): the assumptions of [Chand2023Cover],
[Chand2026MDS] and [Chand2025Trees] and their Lean reading.**

Identifiers: unique, in [0, n^c]; only c = 2 is formalised (`labelSpace :=
.powTeam 2`, F5).

NOT FAITHFUL: the programs receive the degree bound D of the instance and the
rows read D (F6).

Goal: read by ports in a round (`BfsPortsAt`, which reuses the `BFSOutput`
fields as a root flag and port numbers). [Chand2025Trees] Theorem 5.4 assumes
the agents know λ, the largest identifier; the model does not give it, so the
row asks more than the source until a follow-up task adds it (F4; hub task
141).

**Audit of hub task 168 (18 Nov 2026).**

Time: the goal is read in a round, so the row's time is the stabilisation
time; [Chand2025Trees] bounds termination (Alg. 2 l. 17, Alg. 8), which comes
no earlier, so the paper's bound implies the row's.

The termination axis (`.return_`) is inert for this goal: `holdsAt` ignores it
and the engine reads it only in the coverage of exploration families; the
source's termination is not modelled.

λ: the source is ambiguous (§2, Thm 4.7, Thm 5.4: the maximum identifier; Thm
4.6: an upper bound of the ID); the exact maximum would make the root choice
free. See hub task 141.

Memory: under `.powTeam 2` every algorithm is charged ⌈log₂ (team +
labelBound)⌉ ≥ ⌈log₂ n⌉ bits, so an Ω(log n) memory lower bound holds by the
identifier charge alone (E7); a tight memory row must say its lower bound is
the stored identifier. -/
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

end MobilityMatters.Survey.BfsAgents.Models
