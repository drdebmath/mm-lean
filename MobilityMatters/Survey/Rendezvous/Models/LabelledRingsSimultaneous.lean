module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Finite
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Simultaneous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal
public import MobilityMatters.Assemble.GraphAgents.ArbitraryLabels
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Rendezvous.Models.Common

@[expose] public section

/-!
# The model of the variant `labelled_rings_simultaneous` of the family `rendezvous`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Labelled agents in rings, simultaneous start"
of the family `rendezvous`, as the survey records them:
`direction = undirected`, `dynamics = static`, `graph-size = finite`,
`ids = unique`, `start = simultaneous`, `timing = sync`, `topology = ring`.
The axes the variant does not record are the defaults of the family. The
**fault budget** of the variant is `f = 0`: the number of agents that may
misbehave is a parameter of the variant and not of the instance. -/
def axes_labelled_rings_simultaneous : GraphAgentAxes where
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
  topology := .ring
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .finite
  start := .simultaneous
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Labelled agents in
rings, simultaneous start" of the family `rendezvous`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_labelled_rings_simultaneous : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.Any.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Finite.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Simultaneous.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Rendezvous.Goal.meaning

/-- The **model** of the variant "Labelled agents in rings, simultaneous
start" of the family `rendezvous`: two agents of the team meet
([Dessmark2006Deterministic]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Dessmark2006Deterministic] §3 and their Lean reading**
(hub task 311, ruling of 2 Dec 2026).

Graph: rings of unknown size with an adversarial port numbering
([Dessmark2006Deterministic] §3 p.7: "agents know that the underlying graph is
a ring, although, in general, they do not know its size"; §1 p.2 "No coherence
between those local labelings"): `topology := .ring`, `graphSize := .finite`,
`orientation := .unoriented`, anonymous nodes.

Lower row (Thm 3.1 p.9) on the family-wide option-A reading
(`NeedsOmegaTimeT`: an unbounded witness family on which d·log λ grows).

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
-- ); it is the model `assemble axes_labelled_rings_simultaneous familyGoal` of
-- the old engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_labelled_rings_simultaneous_bounded_labels : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.compose axes_labelled_rings_simultaneous familyGoal false parts_labelled_rings_simultaneous

/-- The primary model of the variant `labelled_rings_simultaneous`, composed
from its assumption files; the generated closed equality identifies it with
the delay or arbitrary-label builder used previously
(`GraphAgents/SplitCheckVariants.lean`). -/
noncomputable def model_labelled_rings_simultaneous : Model :=
  Assemble.GraphAgents.Compose.composeArbitrary axes_labelled_rings_simultaneous familyGoal false parts_labelled_rings_simultaneous

/-- Explicit alias for the arbitrary-positive-label model. -/
noncomputable def model_labelled_rings_simultaneous_arbitrary_labels : Model :=
  model_labelled_rings_simultaneous

end MobilityMatters.Survey.Rendezvous.Models
