module

public import MobilityMatters.Survey.BlackHoleSearch.Generated
public import MobilityMatters.Papers.BlackHoleMapLogMoves
public import MobilityMatters.Survey.BlackHoleSearch.GeneratedMapLower
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.MapLogAlgo

@[expose] public section

/-!
# Black hole search with a map: `O(n log n)` moves over the generated model

The generated model of `async-map` (`Models.model_async_map`) is assembled with
`knowledge = map`: an algorithm is a protocol for every instance (a simple 2-connected
port-labelled graph with a home base), the cost is the number of moves before a solved
configuration, against every fair schedule and every position of the black hole.

| source | Lean name | status |
|---|---|---|
| [Dobrev2006Searching] Thm 5.3, `Dobrev2006Searching_async_map_0`: 2 agents, `O(n log n)` moves | `result_async_map` | PROVED |
| survey optimality `optimal_time_async_map`: `Θ(n log n)` moves (`ThetaBoundTimeT`) | `optimal_time_async_map` | PROVED |

The algorithm is [Dobrev2006Searching], Algorithm 3 (*CompleteKnowledge*) with Algorithm 4
(*PartitionC*), `Papers.BlackHoleMapLogMoves.logProtocolCoded`: balanced phases split the
unexplored nodes in two parts by Lemma 5.2 (`Papers.ConnectedPartition.exists_partition`),
each agent explores its part cautiously along a tour, the one that finishes follows the other's
trail and starts the next phase.  At most `2 (log₂ n + 2)(16 n + 16)` moves
(`two_agents_solve_log_moves`).  The partitions and tours are chosen classically from the map;
the model charges moves, not local computation.

The algorithm and its `ClaimT` live in `Lemmas/MapLogAlgo.lean` (hub task 457); `logAlgo`,
`logAlgo_solves`, `moveBound`, `logAlgo_cost` and `moveBound_le` are re-exported here under their
old names, and `result_async_map` is `MapLogAlgo.claim_log`.

`optimal_time_async_map` is generated as the `Θ(n log n)` (`ThetaBoundTimeT`, hub task 169 M4,
`OPTIMALITY_THETA_FROM_SOURCE`); it is `GeneratedMapLower.optimal_time_async_map_theta` (hub
task 339): upper half Algorithms 3-4, lower half [Dobrev2006Searching] Theorem 5.3 via
[Dobrev2007Ring] Theorem 1 on the oriented rings.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedMapLogMoves

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/- The old names of the declarations moved to `Lemmas/MapLogAlgo.lean` (hub task 457). -/
export MobilityMatters.Survey.BlackHoleSearch.MapLogAlgo (logAlgo logAlgo_solves moveBound
  logAlgo_cost moveBound_le)

/-- **The survey's result [Dobrev2006Searching] for `async-map`: two agents, `O(n log n)`
moves — PROVED in the generated model** (the model's cost is the number of moves, against every
fair schedule and every position of the black hole; at most `2 (log₂ n + 2)(16 n + 16)`). -/
theorem result_async_map :
    Claims.black_hole_search.obligation_Dobrev2006Searching_async_map_0 model_async_map
      model_async_map_assumptions :=
  MapLogAlgo.claim_log

#print axioms result_async_map

/-- `optimal_time_async_map`, as generated: the survey's tight time `Θ(n log n)`, proved by hub
task 339 (`GeneratedMapLower.optimal_time_async_map_theta`). -/
theorem optimal_time_async_map :
    Claims.black_hole_search.obligation_optimal_time_async_map model_async_map
      model_async_map_assumptions :=
  GeneratedMapLower.optimal_time_async_map_theta

#print axioms optimal_time_async_map

end MobilityMatters.Survey.BlackHoleSearch.GeneratedMapLogMoves
