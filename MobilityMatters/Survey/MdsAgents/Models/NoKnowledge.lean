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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MdsAgents.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.MdsAgents.Models.Common

@[expose] public section

/-!
# The model of the variant `no_knowledge` of the family `mds-agents`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.MdsAgents.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "No knowledge" of the family `mds-agents`, as
the survey records them: `communication = local`, `direction = undirected`,
`dynamics = static`, `ids = unique`, `timing = sync`. The axes the variant
does not record are the defaults of the family. The **fault budget** of the
variant is `f = 0`: the number of agents that may misbehave is a parameter of
the variant and not of the instance. -/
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
  -- the label space: Chand2023Cover §2 p. 4, Chand2026MDS §1.3 p. 3, Chand2025Trees §2 p. 4:
  -- unique IDs in [0, n^c] for a constant c (counted; only c = 2 is formalised)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "No knowledge" of the
family `mds-agents`: one value file per assumption the engine reads, and the
goal of the family (the split of the engine by assumption,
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
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.MdsAgents.Goal.meaning

/-- The **model** of the variant "No knowledge" of the family `mds-agents`:
the agents mark a minimal dominating set of the graph ([Chand2023Cover]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Audit of hub task 127 (17 Nov 2026): the assumptions of [Chand2023Cover],
[Chand2026MDS] and [Chand2025Trees] and their Lean reading.**

Identifiers: unique, in [0, n^c]; only c = 2 is formalised (`labelSpace :=
.powTeam 2`, F5).

NOT FAITHFUL: the programs receive the degree bound D of the instance and the
rows read D (F6).

Goal: a minimal (not minimum) dominating set, with an agent on every node
(Def. 1 (i)), read in a round. [Chand2023Cover] Theorem 1 (PDF p. 11) is for
the rooted start: its row takes the class `instances` (INSTANCE_CLASS, F1);
the arbitrary start is Theorem 3 (PDF p. 13), with another bound.

**Audit of hub task 280 (18 Nov 2026).**

Time: the goal is read in a round, so the rows' time is the stabilisation
time; [Chand2026MDS] bounds termination (§1.1 p. 2, a termination condition
after dispersion), which comes no earlier, so the papers' bounds imply the
rows'.

The termination axis (`.return_`) is inert for this goal: `holdsAt` ignores it
and the engine reads it only in the coverage of exploration families; the
source's termination is not modelled.

Memory: under `.powTeam 2` every algorithm is charged ⌈log₂ (team +
labelBound)⌉ ≥ ⌈log₂ n⌉ bits, so an Ω(log n) memory lower bound holds by the
identifier charge alone (E7); a tight memory row must say its lower bound is
the stored identifier. -/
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

end MobilityMatters.Survey.MdsAgents.Models
