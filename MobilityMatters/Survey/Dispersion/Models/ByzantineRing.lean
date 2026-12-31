module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# The model of the variant `byzantine_ring` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Weak Byzantine agents on rings" of the family
`dispersion`, as the survey records them: `communication = local`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = weak-byzantine`, `ids = unique`, `timing = sync`, `topology = ring`.
The axes the variant does not record are the defaults of the family. The
**fault budget** of the variant is `f = 1`: the number of agents that may
misbehave is a parameter of the variant and not of the instance. -/
def axes_byzantine_ring : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .weakByzantine
  communication := .local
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
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 1
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Weak Byzantine agents
on rings" of the family `dispersion`: one value file per assumption the engine
reads, and the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_byzantine_ring : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.Ring.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Weak Byzantine agents on rings" of the
family `dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Molla2020WeakRing] and [Augustine2018Tradeoffs] and
their Lean reading** (hub task 201, ruling of 19 Nov 2026):
[Molla2020WeakRing] (arXiv 2004.11439v2) §1.1 pp. 3-4, §1.2 p. 5, Table 1 p.
6, §3 p. 10, Thm 2 p. 11, Thm 3 p. 13, §5 p. 17; [Augustine2018Tradeoffs] Thm
2 p. 6.

Ring and ports: `topology := .ring` (`IsRing`), port numbers the adversary's:
FAITHFUL (§1.1 p. 3). n robots, k = n: the rows' instance predicate
`team = size`. IDs in [1, n]: `labelSpace` default `.team` (labels < k = n),
the paper's assumption (i) shifted to 0..n-1; the variant excludes
[Molla2020WeakRing]'s general [1, n^c] space (§1.1 p. 3). Identifier charged
clog2 k (finding "identifier charge").

Synchronous, all robots awake (p. 5): `timing := .sync`; the start delay is
inert under FSYNC (execDelay 0). Exposed memory read once per round (p. 4):
local communication, one exchange per round (E3); a robot sees the port
another robot enters by (p. 4): in the lights.

Weak Byzantine, cannot fake its ID (p. 4): `Faults/WeakByzantine` (label
always reported). DEVIATIONS: fault budget f = 1 only (GA-budget; 1 ≤
⌊(n-4)/17⌋ iff n ≥ 21, so the row's class is f = 1, n ≥ 21, a special case of
Thm 2); goodCount free: harmless (#200 M4); Byzantine agents may jump instead
of walking (GA-byz-move, planned task 355).

Knowledge of n and f: NOT MODELLED (`knowledge := .none`; GA-known-n, planned
task 141 extended to `composeTCounted` ); f = 1 is fixed by the variant.
Opt-Ring-Dispersion reads n in its schedule (pp. 10-11).

Follow primitive (§3 p. 10; Table 1 p. 6): NOT MODELLED (GA-follow): a move is
computed from the pre-compute lights of the round, so an agent cannot move
through the port a co-located agent chooses in the same round.

Goal: stabilisation (good agents pairwise apart and frozen);
[Molla2020WeakRing] Def. 1 p. 5 also asks the robots to terminate, so the goal
is weaker and upper rows stay implied. Memory: counted (used (state, data,
entry) values, registers, identifier charge). The open questions are text
only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_byzantine_ring familyGoal` of the
-- old engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_byzantine_ring : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_byzantine_ring familyGoal false parts_byzantine_ring

/-- The team belongs to the instance. -/
theorem model_byzantine_ring_teamAt (u : model_byzantine_ring.Algo) (w : model_byzantine_ring.World) :
    model_byzantine_ring.teamAt u w = model_byzantine_ring.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
