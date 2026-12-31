module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGrid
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
# The model of the variant `grid` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Unoriented grids" of the family `dispersion`,
as the survey records them: `communication = local`, `count = k-le-n`,
`direction = undirected`, `dynamics = static`, `faults = none`,
`ids = unique`, `orientation = unoriented`, `timing = sync`,
`topology = grid`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 0`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_grid : GraphAgentAxes where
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

/-- The **meanings of the assumptions** of the variant "Unoriented grids" of
the family `dispersion`: one value file per assumption the engine reads, and
the goal of the family (the split of the engine by assumption,
`scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_grid : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.None.meaning
  nodeMemory := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeMemory.None.meaning
  nodeIds := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.NodeIds.Anonymous.meaning
  topology := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGrid.meaning
  initial := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary.meaning
  direction := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Direction.Undirected.meaning
  count := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Count.KLeN.meaning
  termination := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Termination.Return.meaning
  knowledge := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.None.meaning
  team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
  graphSize := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.GraphSize.Countable.meaning
  start := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning
  goal := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Dispersion.Goal.meaning

/-- The **model** of the variant "Unoriented grids" of the family
`dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of the sources of the variant and their Lean reading** (hub
task 209, ruling of 19 Nov 2026): [Kshemkalyani2020Grids] (arXiv 1812.05352v3)
Thm 1.2 p. 3; [Banerjee2024UnorientedGrids] (arXiv 2405.02002v1) Thm 6 p. 12;
[Himani2025TriangularGrids] Thm 1 p. 15.

Graph: a square grid (task 354). The port numbering is arbitrary as in
[Banerjee2024UnorientedGrids] Thm 6, p. 12. [Kshemkalyani2020Grids] §5.2.1 p.
19 uses a clockwise order; [Himani2025TriangularGrids] uses the triangular
lattice. Those two results remain NOT STATED on this model.

Knowledge: `knowledge := .none` (GA-known-n). [Kshemkalyani2020Grids] gives
the robots m, n, ∆ and k (p. 2, p. 5); [Banerjee2024UnorientedGrids] Thm 6
reads √n (Alg. 2 l. 2, l. 13, p. 9; open without n, §7 (iii) p. 17);
[Himani2025TriangularGrids] needs no n (p. 1, p. 3). Restated with planned
task 141.

Agents: "unique ⌈log k⌉-bit ID taken from [1, k]" ([Kshemkalyani2020Grids] p.
5): `ids := .unique` with labels in [0, k) (the family's default label space
`.team` ), charged `clog2 k` bits by `composeTCounted`: faithful exactly;
[Banerjee2024UnorientedGrids] p. 4 draws O(log k)-bit identifiers, a wider set
(the model is an easier adversary; no `LABEL_SPACES` change). k ≤ n:
`count := .kLeN`, team any. Start: "any initial configuration" (Def. 1 p. 5 of
both): `initial := .arbitrary`. Time: a common clock: `timing := .sync`,
`start := .delay` inert (delay 0). Communication: co-located robots
(`communication := .local`, the view richer than the sources', finding E4); a
robot may write into a co-located robot's memory in both sources and in the
engine. No faults.

Goal: "at most one robot at each node" ([Kshemkalyani2020Grids] Def. 1 p. 5;
[Banerjee2024UnorientedGrids] Def. 1 p. 5): the family's goal is stabilisation
(dispersed and frozen), not termination; [Banerjee2024UnorientedGrids] also
asks the robots to "subsequently terminate", so its upper row would be weaker
and the lower rows are stronger; `termination := .return_` is inert.
`goodCount` is free (1 ≤ goodCount ≤ team): harmless without faults (as #200
M4).

Rows: the lower bounds Ω(√k) time ([Kshemkalyani2020Grids] Table 2 p. 3, proof
[Kumar2026Grid] Thm 1 p. 5; PROVED on square witnesses) and Ω(log k) memory
([Kshemkalyani2020Grids] Table 2 p. 3) are faithful; the latter holds over
`model_grid` by the identifier charge (one-line discharge found in #209,
status upgrade a separate task). The memory optimality is NOT STATED with the
[Kshemkalyani2020Grids] row; the time gap and the three open questions are
text only. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_grid familyGoal` of the old engine,
-- by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_grid : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_grid familyGoal false parts_grid

/-- The team belongs to the instance. -/
theorem model_grid_teamAt (u : model_grid.Algo) (w : model_grid.World) :
    model_grid.teamAt u w = model_grid.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
