module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridOriented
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
# The model of the variant `byzantine_grid` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Weak Byzantine agents on oriented grids" of
the family `dispersion`, as the survey records them: `communication = local`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = weak-byzantine`, `ids = unique`, `orientation = oriented`,
`timing = sync`, `topology = grid`. The axes the variant does not record are
the defaults of the family. The **fault budget** of the variant is `f = 1`:
the number of agents that may misbehave is a parameter of the variant and not
of the instance. -/
def axes_byzantine_grid : GraphAgentAxes where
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
  topology := .grid
  initial := .arbitrary
  orientation := .oriented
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
  -- the label space: Banerjee2025OrientedGridsFT §2 (p. 4): "Each robot contains a unique ID
  -- consisting of O(log n) bits" (only the exponent c = 2 is formalised; the memory charge of
  -- the identifier is the engine's `clog2 k`, hub task 200 M6)
  labelSpace := .powTeam 2

/-- The **meanings of the assumptions** of the variant "Weak Byzantine agents
on oriented grids" of the family `dispersion`: one value file per assumption
the engine reads, and the goal of the family (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_byzantine_grid : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.WeakByzantine.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridOriented.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Weak Byzantine agents on oriented grids" of
the family `dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Banerjee2025OrientedGridsFT] (Thm 3, p. 10; model §2,
pp. 4-5) and their Lean reading** (hub task 200, ruling of 19 Nov 2026).

Graph: a square grid with the local straight-through port rule
(`Topology.SquareGridOriented`; task 354; [Banerjee2025OrientedGridsFT] pp. 2,
7, 10).

Agents: "Each robot contains a unique ID consisting of O(log n) bits" (§2, p.
4): `ids := .unique`, `labelSpace := .powTeam 2` (M6; only c = 2 is
formalised). The identifier is charged in memory as `clog2 k` by
`composeTCounted`, not as `clog2 (k + labelBound)` ≤ 2 clog2 k + 1: a constant
factor. k = n is the instance predicate of the rows (`team = size`); the axis
is `count := .kLeN`.

Faults: "f of them are weak Byzantine (f ≤ n)" (Thm 3, p. 10), weak Byzantine
robots "behave arbitrarily ... except to falsify their own identity" (p. 9):
`faults := .weakByzantine` with the variant's budget f = 1 (M3, declared
deviation: the special case f ≤ 1 of the paper). M4: `goodCount` is free (1 ≤
goodCount ≤ team) and the goal reads only the first goodCount agents; harmless
(coordinator ruling): labels and starts are adversarial, the instance
goodCount = team - |F| is admitted and there the goal is [B] Def 2. Faulty
agents stay or move to an adjacent node (task 355; [B] p. 4).

Start: "n robots are placed arbitrarily" (Thm 3): `initial := .arbitrary`.
Time: "every robot is synchronized to a common clock" (p. 4):
`timing := .sync`; the start delay (`start := .delay`) is inert under
synchronous timing (delay 0). Communication: co-located robots (one
Communicate per CCM cycle, p. 4): `communication := .local`. Knowledge: "the
value of n is not required to be known a priori" (p. 7): `knowledge := .none`.
Nodes: anonymous, no node memory.

Goal: "each node has at most one non-Byzantine robot" and the robots
"subsequently terminate" (Def 2, p. 5): the family's goal is stabilisation
(the good agents dispersed from some round on), not termination;
`termination := .return_` is inert (M7, engine finding). [B]'s robots write
into a co-located robot's memory (p. 4-5), which the engine does not have: a
constant-factor deviation (engine finding). M8: [B]'s proof of Thm 3 is a
sketch (p. 9; odd n without argument).

Rows: the [B] Thm 3 row and the time optimality are STATED ONLY; the lower
bounds Ω(√n) time ([Kshemkalyani2020Grids] p. 3 remark, argument of
[Augustine2018Tradeoffs] §3.1) and Ω(log n) memory ([Augustine2018Tradeoffs]
Thm 2, true here only by the identifier charge) are stated; they are
non-vacuous only once the model has a solver. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_byzantine_grid familyGoal` of the
-- old engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_byzantine_grid : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_byzantine_grid familyGoal false parts_byzantine_grid

/-- The team belongs to the instance. -/
theorem model_byzantine_grid_teamAt (u : model_byzantine_grid.Algo) (w : model_byzantine_grid.World) :
    model_byzantine_grid.teamAt u w = model_byzantine_grid.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
