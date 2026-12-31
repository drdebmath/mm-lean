module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.LocallyFinite
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal
public import MobilityMatters.Assemble.GraphAgents.Delay
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Rendezvous.Models.Common

@[expose] public section

/-!
# The model of the variant `labelled_infinite_trees` of the family `rendezvous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Labelled agents in infinite trees" of the
family `rendezvous`, as the survey records them: `direction = undirected`,
`dynamics = static`, `graph-size = locally-finite`, `ids = unique`,
`timing = sync`, `topology = tree`. The axes the variant does not record are
the defaults of the family. The **fault budget** of the variant is `f = 0`:
the number of agents that may misbehave is a parameter of the variant and not
of the instance. -/
def axes_labelled_infinite_trees : GraphAgentAxes where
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
  topology := .tree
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

/-- The **meanings of the assumptions** of the variant "Labelled agents in
infinite trees" of the family `rendezvous`: one value file per assumption the
engine reads, and the goal of the family (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_labelled_infinite_trees : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Tree.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.LocallyFinite.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal.meaning

/-- The **model** of the variant "Labelled agents in infinite trees" of the
family `rendezvous`: two agents of the team meet
([Dessmark2006Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bhagat2024Deterministic] and their Lean reading** (hub
task 310, ruling of 28 Nov 2026).

Graph (#310 M4, engine finding): the source's trees are infinite and regular,
unoriented (§1.1 p.2, Thm 2.1 p.18). The engine holds finite graphs only
(`GraphAgentInstance` has the nodes `Fin n`, so `graphSize := .locallyFinite`
always holds): infinite trees are NOT STATED. The rows are stated on the
source's finite reading (§4 p.25: "In the case of finite trees, 'regular'
means that all internal nodes have the same degree"), the class
`InternalRegular` (`Survey/Rendezvous/InternalRegular.lean`), bound by
`ROW_BINDINGS`.

Time origin: [Bhagat2024Deterministic] counts from the wake-up of the earlier
agent (§1.1 p.2); the model counts from the later one, so its time is at most
the source's.

Agents (#310 M5): two agents with distinct positive labels
([Dessmark2006Deterministic] p.2, [Kowalski2008Meet] p.3): `ids := .unique`,
arbitrary positive labels (`composeDelay`); `minLabel` is the smaller label,
`labelSpace` the largest. The view has the degree, the entry port
(backtracking, [Kowalski2008Meet] p.3) and the co-located agents
([Dessmark2006Deterministic] p.2: "they become aware of it"); no
communication, no faults; a crossing inside an edge is not a meeting
([Dessmark2006Deterministic] p.2).

Memory (#310 M2): the sources' memory is unlimited; the model bounds the
registers once per instance, over every delay and every round
(`RegBoundedOnD`).

Time (#310 M3): synchronous rounds from adversarial wake-ups (`start :=
.delay`), counted from the wake-up of the later agent (`execDelay`), as in
[Dessmark2006Deterministic] p.2, [Kowalski2008Meet] p.3 and
[TaShma2014Deterministic] §1.2.

Declared deviation (#310 M1): a dormant agent occupies its start node and the
goal (`Family/Rendezvous/Goal.lean`: two agents on one node at some round)
counts meeting it, while the sources create an agent at its startup
([Dessmark2006Deterministic] p.2, [Kowalski2008Meet] p.3). The sources' upper
bounds imply the rows; a Lean upper proof certifies only this weaker goal
(tracker qualifier: restricted, a dormant agent can be met). Lower bounds hold
with simultaneous start (delay 0) and are unaffected. -/
-- The legacy bounded-label model is retained for the qualified existing proofs.
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assemble axes_labelled_infinite_trees familyGoal` of the
-- old engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_labelled_infinite_trees_bounded_labels : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_labelled_infinite_trees familyGoal false parts_labelled_infinite_trees

/-- The primary model of the variant `labelled_infinite_trees`, composed from
its assumption files; the generated closed equality identifies it with the
delay or arbitrary-label builder used previously
(`GraphAgents/SplitCheckVariants.lean`). -/
noncomputable def model_labelled_infinite_trees : Model :=
  Assemble.GraphAgents.Compose.composeDelay axes_labelled_infinite_trees familyGoal parts_labelled_infinite_trees

/-- Explicit alias for the arbitrary-positive-label model. -/
noncomputable def model_labelled_infinite_trees_arbitrary_labels : Model :=
  model_labelled_infinite_trees

end MobilityMatters.Survey.Rendezvous.Models
