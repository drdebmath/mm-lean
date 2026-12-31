module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Crash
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
# The model of the variant `crash_grid` of the family `dispersion`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Crash faults on unoriented grids" of the
family `dispersion`, as the survey records them: `communication = local`,
`count = k-le-n`, `direction = undirected`, `dynamics = static`,
`faults = crash`, `ids = unique`, `orientation = unoriented`, `timing = sync`,
`topology = grid`. The axes the variant does not record are the defaults of
the family. The **fault budget** of the variant is `f = 1`: the number of
agents that may misbehave is a parameter of the variant and not of the
instance. -/
def axes_crash_grid : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .kLeN
  ids := .unique
  algorithm := .deterministic
  faults := .crash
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
  crashes := 1
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "Crash faults on
unoriented grids" of the family `dispersion`: one value file per assumption
the engine reads, and the goal of the family (the split of the engine by
assumption, `scripts/graphagent_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_crash_grid : MobilityMatters.Assemble.GraphAgents.Compose.Parts where
  communication := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local.meaning
  timing := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Timing.Sync.meaning
  ids := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Ids.Unique.meaning
  faults := MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.Crash.meaning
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

/-- The **model** of the variant "Crash faults on unoriented grids" of the
family `dispersion`: the agents disperse: no node hosts two of them
([Augustine2018Tradeoffs]).

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Banerjee2024UnorientedGrids] (Thm 12, §6, p. 17) and
their Lean reading** (hub task 203, ruling of 19 Nov 2026).

Graph: a square grid ([Banerjee2024UnorientedGrids] §2 p. 4;
[Banerjee2025OrientedGridsFT] §2 p. 4). The oriented variant also requires a
local straight-through port rule (task 354; [Banerjee2024UnorientedGrids] p.
2; [Banerjee2025OrientedGridsFT] p. 7).

Agents: "unique ID consisting of O(log k) bits" ([Banerjee2024UnorientedGrids]
p. 4; O(log n) bits in [Banerjee2025OrientedGridsFT] p. 4): `ids := .unique`
with labels in [0, k) (the family's default label space), charged `clog2 k`
bits by `composeTCounted`; a narrower label set than the sources' (an easier
adversary). k ≤ n: `count := .kLeN`. Start: "placed arbitrarily"
([Banerjee2024UnorientedGrids] Def. 1-2 p. 5; [Banerjee2025OrientedGridsFT]
Def. 1 p. 5): `initial := .arbitrary`. Time: a common clock (p. 4):
`timing := .sync`; `start := .delay` is inert under synchronous timing (delay
0). Communication: co-located robots (p. 4): `communication := .local`.

Faults: any number f ≤ k of crashes ([Banerjee2024UnorientedGrids] Thm 1 p. 7,
Thm 12 p. 17; [Banerjee2025OrientedGridsFT] Thm 1 p. 8, f ≤ n): the variant's
budget is f = 1 (GA-budget, declared deviation: the special case f ≤ 1 of the
sources; the witnesses `CrashRotorSolver.solver_crash_grid(_oriented)` are
proved for f ≤ 1 only, which any budget change must re-check). A crashed agent
stays at its node and stays visible to co-located agents with its frozen
memory, while in the sources "a crashed robot is not visible or sensible to
other robots" ([Banerjee2024UnorientedGrids] p. 4;
[Banerjee2025OrientedGridsFT] p. 5) (GA-crash-vis); a source algorithm
transfers through a heartbeat bit (a constant factor in time, one bit), as in
`CrashRotor`.

Goal: "each node has at most one non-faulty robot" and the robots
"subsequently terminate" ([Banerjee2024UnorientedGrids] Def. 2 p. 5;
[Banerjee2025OrientedGridsFT] Def. 1 p. 5): the family's goal is stabilisation
of the good agents (`GoodDisperses`), not termination;
`termination := .return_` is inert. `goodCount` is free (1 ≤ goodCount ≤
team): harmless (coordinator ruling, as #200 M4), since labels and starts are
adversarial.

Knowledge: [Banerjee2024UnorientedGrids] Thm 12 reads n in its stage counters
("while Counter_r < 56 log n + 59 √n", Alg. 3 l. 3 p. 13; Lemmas 7-10;
abstract p. 1: "The robots need to know the value of n for termination"; open
(iii) p. 17), while `knowledge := .none` (#203 F4). The upper row gives the
program the exact size through the task 141 transformer. The lower bounds
Ω(√k) time ([Kshemkalyani2020Grids] Table 2 p. 3, proof [Kumar2026Grid] Thm 1
p. 5) and Ω(log k) memory (identifier charge, hub task 20) are PROVED on
square witnesses. -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/graphagent_assumption_files.json`
-- ); it is the model `assembleTCounted axes_crash_grid familyGoal` of the old
-- engine, by `rfl` (`Assemble/GraphAgents/SplitCheckVariants.lean`).
noncomputable def model_crash_grid : Model :=
  MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted axes_crash_grid familyGoal false parts_crash_grid

/-- The team belongs to the instance. -/
theorem model_crash_grid_teamAt (u : model_crash_grid.Algo) (w : model_crash_grid.World) :
    model_crash_grid.teamAt u w = model_crash_grid.team w := by
  exact MobilityMatters.Assemble.GraphAgents.Compose.composeTCounted_teamAt _ _ _ _ u w

end MobilityMatters.Survey.Dispersion.Models
