module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async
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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Finite
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.GoalAsync
public import MobilityMatters.Formalization.BoundedKnowledge
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels
public import MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemoryArbitrary
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Rendezvous.Models.Common

@[expose] public section

/-!
# The model of the variant `async` of the family `rendezvous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Asynchronous labelled agents" of the family
`rendezvous`, as the survey records them: `direction = undirected`,
`dynamics = static`, `graph-size = finite`, `ids = unique`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_async : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .async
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
  graphSize := .finite
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Asynchronous labelled
agents" of the family `rendezvous`: one value file per assumption the engine
reads, and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_async : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Async.meaning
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
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Finite.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.GoalAsync.meaning

/-- Legacy model for the qualified proofs with labels bounded by team size.
Time is measured in rounds (`epochs := false`). A node meeting or a swap
counts (D1). -/
noncomputable def model_async_bounded_labels : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_async familyGoal false parts_async

/-- [DeMarco2006Asynchronous] Thm 4.1: both agents receive a common size bound. -/
noncomputable def model_async_known_bound : Model :=
  { withBoundFixed (Assemble.GraphAgents.Compose.composeArbitrary
      { axes_async with knowledge := .boundN } familyGoal true
      { parts_async with knowledge :=
          MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.BoundN.meaning }) with
    assumptions := (axesToAssumptions axes_async familyGoal) ++ [("knowledge", "bound-n")] }

/-- The **model** of the variant "Asynchronous labelled agents" of the family
`rendezvous`: two agents of the team meet ([Dessmark2006Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

Hub task 309 (D1): a meeting at a node or a swap in one round counts. Fair
atomic moves model a special case of the continuous edge traversals used by
the sources.

The model has finite connected port graphs and no communication or faults.
Registers are unrestricted ([Czyzowicz2012Everywhere] p. 2: Turing machines):
the task is RendezvousAsyncMemory.task, without RegBoundedOn, because no
algorithm solves the variant under that bound (hub task 6247,
RowsAsync.no_solver). bits is quantitative only under RegBoundedOn, and the
memory rows are Bound.finite. Time is measured in epochs; traversal cost is
NOT STATED.

Agents have distinct positive labels and may start anywhere. The DeMarco Thm
4.1 sibling gives both agents a common size bound and keeps the register
bound, which its proof meets; the primary model gives no size bound. -/
noncomputable def model_async : Model :=
  Assemble.GraphAgents.RendezvousAsyncMemory.composeArbitrary axes_async familyGoal true parts_async

/-- Explicit alias for the arbitrary-positive-label model. -/
noncomputable def model_async_arbitrary_labels : Model :=
  model_async

end MobilityMatters.Survey.Rendezvous.Models
