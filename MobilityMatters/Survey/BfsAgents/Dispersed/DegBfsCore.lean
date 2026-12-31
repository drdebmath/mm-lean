module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCoreDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsShape
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsStepLev
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsStepMx
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsStepStop
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsInvAll
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsFreeze
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsNoStop
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsRec
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsAssemble

@[expose] public section

/-!
# bfs-agents / dispersed: the BFS of [8] with the O(m log n) cutoff (subtask of hub task 3007)

Proves `CoreBfsSpec` (DegBfsDefs.lean) from the graph fact `LevelsBfs`: the level-synchronous
BFS of [8] ([Chand2025Trees] §5, Alg. 8 lines 2-3) with done-detection by convergecast to the
root, a stop broadcast, and a common cutoff computed from `n` and `m`.

Split (hub task 3046) into the rule file `DegBfsCoreDefs.lean` (`dbStep`, `dbOut`, `dbDone`,
`dbBack`, phase length `λ = 2 dg + 4`, cutoff `R = m log₂ n + 1`) and nine pieces:

| source | Lean name | status |
|---|---|---|
| shape of the run | `db_shape` (`DegBfsShape.lean`) | subtask |
| one phase: levels, deepest levels, stop flags | `db_stepLev`, `db_stepMx`, `db_stepStop` | subtasks |
| the phase invariant up to the cutoff | `db_invAll` (`DegBfsInvAll.lean`) | subtask |
| success: frozen after the stop broadcast | `db_freeze` (`DegBfsFreeze.lean`) | subtask |
| failure: no stop before the cutoff | `db_noStop` (`DegBfsNoStop.lean`) | subtask |
| records of `O(log n)` bits | `db_rec` (`DegBfsRec.lean`) | subtask |
| assembly into `CoreBfsSpec` | `db_core` (`DegBfsAssemble.lean`) | subtask |
| [Chand2025Trees] Alg. 8 lines 2-3, BFS of [8] with the cutoff | `core_of_levels` | PROVED from the pieces |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- [Chand2025Trees] Alg. 8 lines 2-3: the BFS of [8] for `O(m log n)` rounds; it finishes and
the tree is known by ports, or all agents switch at a common round, home, with their input. -/
theorem core_of_levels (hL : LevelsBfs) : CoreBfsSpec := by
  have hS := db_shape
  have hI := db_invAll (db_stepLev hS) (db_stepMx hS) (db_stepStop hS)
  exact db_core hL hS hI (db_freeze hS hI) (db_noStop hS hI) (db_rec hS)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
