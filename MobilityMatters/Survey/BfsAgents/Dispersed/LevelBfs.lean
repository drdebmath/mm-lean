module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsShape
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsSound
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsSlot
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsHop
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsDegSum
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsLive
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsRec
public import MobilityMatters.Survey.BfsAgents.Dispersed.LevelBfsWrap

@[expose] public section

/-!
# bfs-agents / dispersed: BFS by level propagation ([Chand2025Trees] Alg. 7, Lemmas 5.1-5.2)

Piece (d) of hub task 2989.
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- [Chand2025Trees] Lemmas 5.1-5.2: Alg. 7 with the common length `L` for `log λ` builds a BFS tree
in `O(m log n)` rounds with `O(log n)`-bit records. -/
theorem exists_levelBfs : LevelBfsExists := by
  have hS := lvShape
  have hD := lvSound_of hS
  exact levelBfs_of_pieces hS hD
    (lvLive_of hS hD (lvSlot_of hS hD) (lvHop_of hS hD) lvDegSum) (lvRec_of hS hD)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
