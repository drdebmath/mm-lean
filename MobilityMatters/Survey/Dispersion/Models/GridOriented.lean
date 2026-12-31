module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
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
# The model of the variant `grid_oriented` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Oriented grids" of the family `dispersion`,
as the survey records them: `communication = local`, `count = k-le-n`,
`direction = undirected`, `dynamics = static`, `faults = none`,
`ids = unique`, `orientation = oriented`, `timing = sync`, `topology = grid`.
The axes the variant does not record are the defaults of the family. The
**fault budget** of the variant is `f = 0`: the number of agents that may
misbehave is a parameter of the variant and not of the instance. -/
def axes_grid_oriented : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .none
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
  crashes := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Oriented grids" of the
family `dispersion`: one value file per assumption the engine reads, and the
goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_grid_oriented : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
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

/-- The **model** of the variant "Oriented grids" of the family `dispersion`:
the agents disperse: no node hosts two of them ([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Kumar2026Grid] (arXiv 2610.16935v1, preprint; Thm 2 p.
19, Thm 3 pp. 20-21) and [Kshemkalyani2020Grids] (Table 2 p. 3) and their Lean
reading** (hub task 210, ruling of 19 Nov 2026).

Graph: a square grid with the local straight-through port rule (task 354).
[Kumar2026Grid] §2.1 pp. 3-4 uses globally consistent compass labels for its
upper bound.

Agents: "a unique identifier of O(log k) bits", identifiers of size at most
k^O(1) ([Kumar2026Grid] §2.2 p. 4); [Kshemkalyani2020Grids] p. 2: IDs in [1,
k]. `ids := .unique` with labels in [0, k) (the family's default label space),
charged `clog2 k` bits by `composeTCounted` (finding "identifier charge");
narrower than [Kumar2026Grid]'s range (an easier adversary, declared), equal
to [Kshemkalyani2020Grids]'s. [Kumar2026Grid]'s memory count includes the
identifier (Thm 2 proof p. 20), as the charge does; the Ω(log k) memory row
holds by the charge. k ≤ n: `count := .kLeN`; any team.

Knowledge: "Agents know neither n, the diameter D, nor k" ([Kumar2026Grid] p.
2): `knowledge := .none` is faithful. Start: any initial configuration, rooted
included ([Kumar2026Grid] pp. 1-2, §2.3 p. 4): `initial := .arbitrary`. Time:
synchronous rounds (p. 2, p. 4): `timing := .sync`, the start delay inert.
Communication: an agent reads the states of the agents at its node (p. 4):
`communication := .local`, co-located lights (E4); no detection of agents
crossing on an edge, in the source and in the engine. Faults: none.

Goal: "every agent stops" at distinct nodes ([Kumar2026Grid] §2.3 p. 4, Thm 3
p. 21): the family's goal is stabilisation (dispersed and frozen), not
termination; `termination := .return_` is inert (finding "stabilisation vs
termination"); upper rows are weaker, lower rows stronger than the source's.
The survey's notes record that no stop rule for a recruitable settled agent is
given (open row 2). The proofs of [Kumar2026Grid] are not independently
checked.

Rows: the [Kumar2026Grid] upper row and both optimality rows remain NOT STATED
(they require the source's compass). The lower bounds Ω(√k) time and Ω(log k)
memory (by the identifier charge) are stated; the three open questions are
text only (comments in the claims file). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_grid_oriented familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_grid_oriented : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_grid_oriented familyGoal false parts_grid_oriented

/-- The team belongs to the instance. -/
theorem model_grid_oriented_teamAt (u : model_grid_oriented.Algo) (w : model_grid_oriented.World) :
    model_grid_oriented.teamAt u w = model_grid_oriented.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
