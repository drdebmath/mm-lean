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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.TreasureHunt.Models.Common

@[expose] public section

/-!
# The model of the variant `infinite_degrees` of the family `treasure-hunt`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.TreasureHunt.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Anonymous graphs with possibly infinite
degrees" of the family `treasure-hunt`, as the survey records them:
`direction = undirected`, `dynamics = static`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_infinite_degrees : GraphAgentAxes where
  dynamics := .static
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

/-- The **meanings of the assumptions** of the variant "Anonymous graphs with
possibly infinite degrees" of the family `treasure-hunt`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_infinite_degrees : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal.meaning

/-- The **model** of the variant "Anonymous graphs with possibly infinite
degrees" of the family `treasure-hunt`: the hunter reaches the treasure
([TaShma2014Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**Source audit (hub task 320).** [Pattanayak2024Treasure] §1.2 and Thm 2.1:
one deterministic hunter, initially unaware of the connected, undirected port
graph, with no help or faults. It finds the treasure on arrival. The source
allows countably infinite degrees, but GraphAgentInstance has vertices Fin n
and ports Fin D. The admitted instances coincide with those of the finite
variant; the path-type weight w(s,t) of Thm 2.1 is absent.

The program has finitely many control states and an optional unbounded ℕ
register (`usesReg`), with a bound on its contents required separately on each
admitted instance. This permits the source's unbounded-memory hunter on the
finite instances represented here. The model reads synchronous rounds from
wake-up and the treasure-arrival goal. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_infinite_degrees familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_infinite_degrees : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_infinite_degrees familyGoal false parts_infinite_degrees

end MobilityMatters.Survey.TreasureHunt.Models
