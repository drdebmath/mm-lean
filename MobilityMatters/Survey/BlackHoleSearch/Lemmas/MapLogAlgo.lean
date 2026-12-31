module

public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncMap
public import MobilityMatters.Papers.BlackHoleRingLower
public import MobilityMatters.Papers.BlackHoleMapLogMoves

@[expose] public section

/-!
# Black hole search with a map: the two-agent `O(n log n)` algorithm (hub task 457)

A lemma file of the family (variant `async-map`, model `Models.model_async_map`).  It holds the
one copy of the algorithm and its `ClaimT` upper half, shared by `GeneratedMapLogMoves.lean`
(the row `result_async_map`) and `GeneratedMapLower.lean` (the upper half of
`optimal_time_async_map_theta`, hub task 339), which used to repeat it.

The algorithm is [Dobrev2006Searching], Algorithm 3 (*CompleteKnowledge*) with Algorithm 4
(*PartitionC*), `Papers.BlackHoleMapLogMoves.logProtocolCoded`: at most
`2 (log₂ n + 2)(16 n + 16)` moves (`two_agents_solve_log_moves`).  Whiteboard size is not
certified (engine finding E2).

| source | Lean name | status |
|---|---|---|
| [Dobrev2006Searching] Thm 5.3 (Alg. 3-4): two agents, `O(n log n)` moves, as the `ClaimT` of the generated row `obligation_Dobrev2006Searching_async_map_0` | `claim_log` | PROVED |
| (glue) the algorithm solves every instance, its cost bound | `logAlgo_solves`, `logAlgo_cost`, `moveBound_le` | PROVED |

The inhabitation witness of the `ClaimT` is the oriented ring of three nodes (`ringInst 2`),
an admitted instance (`admitted`: the variant has no sense of direction, engine finding E7).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.MapLogAlgo

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## The instances -/

/-- The oriented ring of `m + 1 ≥ 3` nodes (`ringL`, port `0` clockwise), home base `0`, as an
instance of the model: a simple 2-connected graph. -/
def ringInst (m : ℕ) (hm : 2 ≤ m) : GraphInst where
  n := m + 1
  D := 2
  G := Papers.BlackHoleRingTwoAgents.ringL (m + 1) (by omega) Papers.BlackHoleRingLower.lab0
  h := 0
  noLoops := Papers.BlackHoleRingTwoAgents.ringL_noLoops (by omega) _
  twoConnected := Papers.BlackHoleRingTwoAgents.ringL_twoConnected (by omega) _

/-- Every instance of the variant is admitted (the agents have a map, no sense of direction). -/
theorem admitted (w : World axes_async_map.topology) : Admitted axes_async_map w := by
  intro h; exact absurd h (by decide)

/-! ## The algorithm -/

/-- The `O(n log n)` two-agent algorithm with a map: the protocol of the instance. -/
noncomputable def logAlgo : MapAlgo .arbitrary .async where
  P w := Papers.BlackHoleMapLogMoves.logProtocolCoded (w : GraphInst).G (w : GraphInst).h
  k := 2

/-- **The algorithm solves every instance.** -/
theorem logAlgo_solves (w : GraphInst) :
    SolvesAt axes_async_map (logAlgo : Algo axes_async_map) w := by
  intro b hb
  change Solves w.G w.h b (Papers.BlackHoleMapLogMoves.logProtocolCoded w.G w.h) 2
  exact Papers.BlackHoleMapLogMoves.two_agents_solve_log w.G w.noLoops w.twoConnected w.h b hb

/-- The bound on the moves. -/
def moveBound (n : ℕ) : ℕ := 2 * ((Nat.log2 n + 2) * (16 * n + 16))

/-- **The cost of the algorithm is at most `2 (log₂ n + 2)(16 n + 16)`** on every instance. -/
theorem logAlgo_cost (w : GraphInst) :
    CostBound axes_async_map (logAlgo : Algo axes_async_map) w (moveBound w.n) := by
  change ∀ b : Fin w.n, b ≠ w.h → ∀ σ : ℕ → Fin 2 × Bool, Fair σ →
    ∃ T, Solved (net w.G) b (run (net w.G) b w.h
        (Papers.BlackHoleMapLogMoves.logProtocolCoded w.G w.h) σ T) ∧
      movesBefore (net w.G) b w.h
        (Papers.BlackHoleMapLogMoves.logProtocolCoded w.G w.h) σ T ≤ moveBound w.n
  intro b hb σ hσ
  have h := Papers.BlackHoleMapLogMoves.two_agents_solve_log_moves w.G w.noLoops w.twoConnected
    w.h b hb σ hσ
  simp only [Fintype.card_fin] at h
  obtain ⟨T, hT, hm⟩ := h
  exact ⟨T, hT, hm⟩

/-- `2 (log₂ n + 2)(16 n + 16) ≤ 192 n log₂ n` for `n ≥ 2`. -/
theorem moveBound_le (n : ℕ) (hn : 2 ≤ n) : moveBound n ≤ 192 * (n * Nat.log2 n) := by
  have hL : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 (by simpa using hn)
  unfold moveBound
  have h1 : Nat.log2 n + 2 ≤ 3 * Nat.log2 n := by omega
  have h2 : 16 * n + 16 ≤ 32 * n := by omega
  calc 2 * ((Nat.log2 n + 2) * (16 * n + 16)) ≤ 2 * ((3 * Nat.log2 n) * (32 * n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 192 * (n * Nat.log2 n) := by ring

/-! ## The upper half -/

/-- **[Dobrev2006Searching] for `async-map`: two agents, `O(n log n)` moves** over the generated
model (the cost is the number of moves, against every fair schedule and every position of the
black hole; at most `2 (log₂ n + 2)(16 n + 16) ≤ 192 n log₂ n`). -/
theorem claim_log :
    ClaimT model_async_map (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite
      (Bound.bigO (fun w => model_async_map.size w * Nat.log2 (model_async_map.size w))) := by
  classical
  refine MobilityMatters.Formalization.Claim.claimT_of_admitted
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  refine ⟨(logAlgo : Algo axes_async_map), fun _ => le_rfl, trivial, trivial,
    ⟨⟨192, fun w => ?_⟩, fun w _ => ⟨_, logAlgo_cost w⟩⟩,
    ⟨ringInst 2 le_rfl, admitted _⟩, fun w _ => logAlgo_solves w⟩
  change cost axes_async_map (logAlgo : Algo axes_async_map) w ≤
    192 * (w.n * Nat.log2 w.n) + 192
  have h1 := cost_le axes_async_map (logAlgo : Algo axes_async_map) w _ (logAlgo_cost w)
  have hn : 2 ≤ w.n := by have := w.twoConnected.1; rw [Fintype.card_fin] at this; omega
  have h2 := moveBound_le w.n hn
  omega

end MobilityMatters.Survey.BlackHoleSearch.MapLogAlgo
