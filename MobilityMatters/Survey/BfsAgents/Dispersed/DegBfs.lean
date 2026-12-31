module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsLevels
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsWrap
public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsCore

@[expose] public section

/-!
# bfs-agents / dispersed: the O(diam·Δ) BFS with a cutoff ([Chand2025Trees] §5, Alg. 8 l. 2-3, after [8])

Piece (c) of hub task 2989. Split (hub task 3007) into a sorry-free interface file and three
pieces (`DegBfsDefs.lean`):

| source | Lean name | status |
|---|---|---|
| level-synchronous BFS gives distances | `levels_bfs` (`DegBfsLevels.lean`) | subtask |
| [8] BFS with the O(m log n) cutoff, bounds `C m log n + C`, `C (diam+1)(D+1)` | `core_of_levels` (`DegBfsCore.lean`) | subtask |
| the bound `C min(diam·D, m log n) + C` | `degBfs_of_core` (`DegBfsWrap.lean`) | subtask |
| Alg. 8 lines 2-3 | `exists_degBfs` | PROVED from the three pieces |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- [Chand2025Trees] Alg. 8 lines 2-3: the root runs the O(diam·Δ) BFS of [8] for `O(m log n)`
rounds; it either finishes, or all agents switch to level propagation at a common round. -/
theorem exists_degBfs : DegBfsExists := by
  exact degBfs_of_core (core_of_levels levels_bfs)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
