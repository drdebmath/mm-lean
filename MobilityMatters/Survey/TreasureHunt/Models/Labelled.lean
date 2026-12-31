module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.LocallyFinite
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.TreasureHunt.Models.Common

@[expose] public section

/-!
# The model of the variant `labelled` of the family `treasure-hunt`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.TreasureHunt.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Labelled nodes, locally finite graphs" of the
family `treasure-hunt`, as the survey records them: `direction = undirected`,
`dynamics = static`, `graph-size = locally-finite`, `node-ids = labelled`. The
axes the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_labelled : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .none
  nodeIds := .labelled
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .locallyFinite
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Labelled nodes,
locally finite graphs" of the family `treasure-hunt`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_labelled : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Anonymous.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Labelled.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Arbitrary.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.LocallyFinite.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal.meaning

/-- The **model** of the variant "Labelled nodes, locally finite graphs" of
the family `treasure-hunt`: the hunter reaches the treasure
([TaShma2014Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Source audit (hub task 320).** [Bouchard2023Almost] §1.2 and Thm 5.1: one
deterministic hunter on an unknown, connected undirected port graph, without
help, communication or faults. The adversary chooses the start and treasure.
The engine admits finite graphs; the source also allows infinite locally
finite graphs. The graph has injective nodeLabel and labelsVisible = true; the
view exposes the node label, degree and entry port.

The program has finitely many control states and an optional unbounded ℕ
register (`usesReg`), with a bound on its contents required separately on each
admitted instance. This permits the source's unbounded-memory hunter on the
finite instances represented here. The goal is arrival at the treasure. The
time measure counts synchronous rounds from wake-up, bounding the paper's edge
traversals for one hunter. The bound of Thm 5.1 is stated with one hunter
using the BallEdgesModel quantity, on the class of source radius at least 2.

The rows R1/R2 are read on `model_labelled_firstHit`, which differs from
`model_labelled` only in the per-round goal (first hit at round r, not
eventual reach); the generated model's per-round goal is vacuous in time
(#319, #320); retire the sibling when the family reader is round-sensitive
(#1364). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_labelled familyGoal` of the old engine, by
-- `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_labelled : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_labelled familyGoal false parts_labelled

end MobilityMatters.Survey.TreasureHunt.Models
