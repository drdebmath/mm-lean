module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LeaderDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessSim
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisit
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessBridge

@[expose] public section

/-!
# bfs-agents / dispersed: the leader election for one guessed label length (subtask of hub task 3006)

Proves `GuessSpec` (LeaderDefs.lean): [Chand2025Trees] Alg. 1-6 (Thm 4.7) for a guessed length `L`,
with failure detection, a success certificate and the aggregation of `n`, `m`, the largest degree
and the largest label.

Split (hub task 3038) at the visit model of `GuessDefs.lean`: every macro round an agent stays home
or visits one neighbour and comes back (two rounds of the abstract run).

| source | Lean name | status |
|---|---|---|
| visit model, simulating rule | `VProg`, `vRun`, `vStep` (`GuessDefs.lean`) | definitions (hub task 3071) |
| exact simulation | `vSim_holds` (`GuessSim.lean`) | PROVED (hub task 3072) |
| Alg. 1-6 and §4.3 aggregation in the visit model | `exists_vGuessSpec` (`GuessVisit.lean`) | PROVED (hub task 3073) |
| `GuessSpec` from the two | `guessSpec_of_visit` (`GuessBridge.lean`) | PROVED (hub task 3074) |
| election for one guess | `exists_guessSpec` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- [Chand2025Trees] Alg. 1-6 and the aggregation of §4.3 for one guessed length `L` and budget
`B`. -/
theorem exists_guessSpec : GuessSpec :=
  guessSpec_of_visit vSim_holds exists_vGuessSpec

end MobilityMatters.Survey.BfsAgents.DispersedAbs
