module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal
public import MobilityMatters.Assemble.GraphAgents.Delay
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Rendezvous.Models.Common

@[expose] public section

/-!
# The model of the variant `infinite_degrees` of the family `rendezvous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Labelled agents, graphs with infinite
degrees" of the family `rendezvous`, as the survey records them:
`direction = undirected`, `dynamics = static`, `ids = unique`,
`timing = sync`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_infinite_degrees : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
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

/-- The **meanings of the assumptions** of the variant "Labelled agents,
graphs with infinite degrees" of the family `rendezvous`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_infinite_degrees : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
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
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal.meaning

/-- The **model** of the variant "Labelled agents, graphs with infinite
degrees" of the family `rendezvous`: two agents of the team meet
([Dessmark2006Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over. -/
-- The legacy bounded-label model is retained for the qualified existing proofs.
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_infinite_degrees familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_infinite_degrees_bounded_labels : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_infinite_degrees familyGoal false parts_infinite_degrees

/-- The primary model of the variant `infinite_degrees`, composed from its
assumption files; the generated closed equality identifies it with the delay
or arbitrary-label builder used previously
(`GraphAgents/SplitCheckVariants.lean`). -/
noncomputable def model_infinite_degrees : Model :=
  Assemble.GraphAgents.Compose.composeDelay axes_infinite_degrees familyGoal parts_infinite_degrees

/-- Explicit alias for the arbitrary-positive-label model. -/
noncomputable def model_infinite_degrees_arbitrary_labels : Model :=
  model_infinite_degrees

end MobilityMatters.Survey.Rendezvous.Models
