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
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Decontamination.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Decontamination.Models.Common

@[expose] public section

/-!
# The model of the variant `unknown_monotone` of the family `decontamination`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Decontamination.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Unknown graphs, monotone strategies" of the
family `decontamination`, as the survey records them:
`direction = undirected`, `dynamics = static`. The axes the variant does not
record are the defaults of the family. The **fault budget** of the variant is
`f = 0`: the number of agents that may misbehave is a parameter of the variant
and not of the instance. -/
def axes_unknown_monotone : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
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
  knowledge := .unknown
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
  -- the label space: Ilcinkas2009Monotonicity §1.1 (p. 2): "searchers ... have distinct IDs in
  -- {1, …, |V(G)|}" (read as the dense labels [0, k) of `.team`, a subset of the source's
  -- assignments; the identifier is not charged, memory is not a measure of the variant; hub
  -- task 96)
  labelSpace := .team

/-- The **meanings of the assumptions** of the variant "Unknown graphs,
monotone strategies" of the family `decontamination`: one value file per
assumption the engine reads, and the goal of the family (the split of the
engine by assumption, `scripts/graphagent_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_unknown_monotone : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.None.meaning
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
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Unknown.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Decontamination.Goal.meaning

/-- The **model** of the variant "Unknown graphs, monotone strategies" of the
family `decontamination`: a team of agents decontaminates the network, and the
clean part stays connected ([Barriere2002Capture]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Ilcinkas2009Monotonicity] and their Lean reading** (hub
task 96, coordinator ruling of 25 Nov 2026, route B). Source §1.1 (p.2): an
undirected connected simple graph with anonymous nodes and port numbers;
searchers with distinct identifiers in `{1,…,n}`, all starting at one home
base `v₀`, with no information on the graph; whiteboards they read, erase and
write in fair mutual exclusion; synchronous for the lower bound (Theorem 2,
p.3) and asynchronous for the upper bound (Theorem 4, p.11). Lean:
`ids := .unique` (the team's labels are the dense `[0,k)` of `.team`, a subset
of the source's assignments in `{1,…,n}` ); `timing := .sync` (the setting of
Theorem 2); `knowledge := .unknown` (`Knowledge.Unknown`: no information is
given to the program, and the goal's guard `isUnknown` then asks for
`Monotone` ). Before hub task 96 the model had anonymous asynchronous agents
and knowledge `none`: the `Monotone` guard was dead, and from one home base
the agents could be scheduled in lockstep, so the upper-bound row was false.

Goal: monotone connected **node** decontamination (`Goal ∧ CleanConnected ∧
Monotone`); the source clears **edges** (`mcs(G,v₀)` is the monotone connected
edge-search number). The difference is the one recorded by APPROVAL #56 (Q2).

Home base: the axis `initial` stays `arbitrary` (the family's default), so the
model also admits dispersed starts; a row in the source's setting takes the
class `homeBase_unknown_monotone` (`Survey/Decontamination/SearchNumber.lean`)
explicitly.

Boards: `nodeMemory := .none`. The graph-agent engine's whiteboard is written
by the adversary and read-only for the agents (engine finding GA-wb, planned
task 365), so it is no closer to the source's writable boards; with `none` the
admitted runs are a subset of those of `whiteboard`. The pinned sibling
`model_unknown_monotone_lb`
(`Survey/Decontamination/MonotoneSearchModel.lean`), on which Theorem 2 is
stated (`Formalization/Previews/Decontamination.lean`, E3, STATED ONLY), has
these axes with `nodeMemory := .whiteboard`
(`axes_unknown_monotone_lb_eq_variant`), and it counts time in epochs
(`composeT … true`, the flag of the old asynchronous variant) where this
synchronous model counts rounds; a lower bound on the agents proved here would
transfer to it, but no transfer theorem is claimed. Theorem 4 (asynchronous,
writable boards, edge search) is NOT STATED. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleT axes_unknown_monotone familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_unknown_monotone : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeT axes_unknown_monotone familyGoal false parts_unknown_monotone

/-- The team belongs to the instance. -/
theorem model_unknown_monotone_teamAt (u : model_unknown_monotone.Algo) (w : model_unknown_monotone.World) :
    model_unknown_monotone.teamAt u w = model_unknown_monotone.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeT_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Decontamination.Models
