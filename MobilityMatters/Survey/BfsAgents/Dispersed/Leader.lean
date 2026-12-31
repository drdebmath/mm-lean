module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases
public import MobilityMatters.Survey.BfsAgents.Dispersed.LeaderBlocks
public import MobilityMatters.Survey.BfsAgents.Dispersed.LeaderWrap
public import MobilityMatters.Survey.BfsAgents.Dispersed.LeaderGuess

@[expose] public section

/-!
# bfs-agents / dispersed: leader election without a known `λ` ([Chand2025Trees] Thm 4.7, §4.3)

Piece (b) of hub task 2989. Split (hub task 3006) into doubling blocks on the global clock:
block `k` runs the election for the guessed label length `2k+2` with the budget `blockLen C k`;
the first block that reports success ends the phase (`LeaderDefs.lean`).

| source | Lean name | status |
|---|---|---|
| schedule arithmetic | `block_bound` (`LeaderBlocks.lean`) | subtask |
| Alg. 1-6 for one guessed length, with failure detection and aggregation | `exists_guessSpec` (`LeaderGuess.lean`) | subtask |
| doubling wrapper | `leaderPhase_of_guess` (`LeaderWrap.lean`) | subtask |
| Thm 4.7 without `λ` | `exists_leaderPhase` | PROVED from the three pieces |

Deviation from the paper (declared in hub task 2989): `λ` is not known; the agents find a common
label length (the bit length of the largest label, at most `4 log₂ n + 4`).
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- [Chand2025Trees] Thm 4.7 and §4.3 (Alg. 6 with the aggregation of `n`, `m`, `Δ`), with the
label length found by the agents instead of a known `λ`. -/
theorem exists_leaderPhase : LeaderPhaseExists :=
  leaderPhase_of_guess block_bound exists_guessSpec

end MobilityMatters.Survey.BfsAgents.DispersedAbs
