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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Simultaneous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels
public import MobilityMatters.Assemble.GraphAgents.Rooted
public import MobilityMatters.Survey.Rendezvous.OrientedRooted
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Rendezvous.Models.Common

@[expose] public section

/-!
# The model of the variant `labelled_infinite_trees_simultaneous` of the family `rendezvous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Labelled agents in infinite trees,
simultaneous start" of the family `rendezvous`, as the survey records them:
`direction = undirected`, `dynamics = static`, `graph-size = locally-finite`,
`ids = unique`, `start = simultaneous`, `timing = sync`, `topology = tree`.
The axes the variant does not record are the defaults of the family. The
**fault budget** of the variant is `f = 0`: the number of agents that may
misbehave is a parameter of the variant and not of the instance. -/
def axes_labelled_infinite_trees_simultaneous : GraphAgentAxes where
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
  start := .simultaneous
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Labelled agents in
infinite trees, simultaneous start" of the family `rendezvous`: one value file
per assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_labelled_infinite_trees_simultaneous : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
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
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Simultaneous.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal.meaning

/-- The **model** of the variant "Labelled agents in infinite trees,
simultaneous start" of the family `rendezvous`: two agents of the team meet
([Dessmark2006Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Bhagat2024Deterministic] and their Lean reading** (hub
task 311, ruling of 2 Dec 2026).

Graph (#310 M4): the source's trees are infinite; the engine holds finite
graphs only (`Fin n` nodes), so infinite trees are NOT STATED. The lower row
(Thm 2.2, Cor 2.3) is stated on finite internally regular trees (§4 p.25),
`InternalRegular`, bound by `ROW_BINDINGS`.

Oriented trees (#2381, finite §4 p.25 specialisation):
`model_labelled_infinite_trees_simultaneous_oriented`
(`composeArbitraryRooted`) equips the finite trees of this variant with a
unique root-only mark (`w.nodeLabel r = 0`, filtered by `Readings.rootOnly` so
only `view.node = some 0` is visible at the root) and port 0 directed toward
that root (`PortsTowardRoot`). Thms 3.1-3.3 are stated over this sibling
(`ROW_BINDINGS`, STATED ONLY) and the no-advice question of §4 p.25 is stated
as OPEN. The earlier unoriented arbitrary-label model and #311's `startBall`
/`InternalRegular` lower row stay in use.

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

Time and start (#311): synchronous rounds with simultaneous start (`start :=
.simultaneous`; `execOk` forces `sched 0 = Set.univ`, `Compose.lean` ), as in
[Dessmark2006Deterministic] §3 p.7-9 and [Bhagat2024Deterministic] §1.1 p.2.
No agent is dormant, so the #310 M1 deviation does not arise. -/
-- The legacy bounded-label model is retained for the qualified existing proofs.
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model
-- `assemble axes_labelled_infinite_trees_simultaneous familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_labelled_infinite_trees_simultaneous_bounded_labels : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_labelled_infinite_trees_simultaneous familyGoal false parts_labelled_infinite_trees_simultaneous

/-- The primary model of the variant `labelled_infinite_trees_simultaneous`,
composed from its assumption files; the generated closed equality identifies
it with the delay or arbitrary-label builder used previously
(`GraphAgents/SplitCheckVariants.lean`). -/
noncomputable def model_labelled_infinite_trees_simultaneous : Model :=
  Assemble.GraphAgents.Compose.composeArbitrary axes_labelled_infinite_trees_simultaneous familyGoal false parts_labelled_infinite_trees_simultaneous

/-- Explicit alias for the arbitrary-positive-label model. -/
noncomputable def model_labelled_infinite_trees_simultaneous_arbitrary_labels : Model :=
  model_labelled_infinite_trees_simultaneous

/-- Oriented finite-tree model with a unique root-only mark (`w.nodeLabel r = 0`) and port 0
directed toward that root (`PortsTowardRoot`), simultaneous starts, for [Bhagat2024Deterministic]
Thms 3.1-3.3 and §4 p.25 (hub task #2381). -/
noncomputable def model_labelled_infinite_trees_simultaneous_oriented : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeArbitraryRooted
    axes_labelled_infinite_trees_simultaneous familyGoal false parts_labelled_infinite_trees_simultaneous
    (fun w => ∃ r : Fin w.n, w.nodeLabel r = 0 ∧ MobilityMatters.Survey.Rendezvous.PortsTowardRoot w r)

end MobilityMatters.Survey.Rendezvous.Models
