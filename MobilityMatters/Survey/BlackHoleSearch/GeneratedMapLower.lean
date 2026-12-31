module

public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncMap
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.MapLogAlgo
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.RingLowerArith

@[expose] public section

/-!
# Black hole search with a map: `Ω(n log n)` and `Θ(n log n)` moves over the generated model

Hub task 339 (follow-up (a) of the approved pilot contract of audit #169).  The variant
`async-map` (asynchronous agents with whiteboards and the map of the graph, simple
2-connected port graphs with a home base, cost = moves), model `Models.model_async_map`.

| source | Lean name | status |
|---|---|---|
| [Dobrev2006Searching] Thm 5.3 p.25 ("the cost optimality follows from the `Ω(n log n)` lower bound for ring networks") → [Dobrev2007Ring] Thm 1 p.72: `Ω(n log n)` moves | `lb_async_map_time` (via `Papers.BlackHoleRingLower.lower_bound`) | PROVED |
| [Dobrev2006Searching] Thm 5.3: two agents, `O(n log n)` moves (upper half) | `claim_log` (= `MapLogAlgo.claim_log`, the statement of `GeneratedMapLogMoves.result_async_map`) | PROVED |
| survey optimality of `time` for `async-map`: `Θ(n log n)` | `optimal_time_async_map_theta` | PROVED |
| non-vacuity: the two-agent algorithm solves every admitted instance, time-bounded on each | `lb_nonvacuous` | PROVED |

**The `Ω` half.**  The oriented ring `ringL (m+1) _ lab0` (port `0` clockwise) with home base
`0` is a simple 2-connected port graph, hence an admitted instance of the model (engine finding
E7; every instance is admitted, the variant has no sense of direction).  With the map, an
algorithm plays one protocol per instance (`MapAlgo`, `Assemble/BlackHole.lean:296`); the one it
plays on that ring is a protocol of the papers' asynchronous model, so
`BlackHoleRingLower.lower_bound` ([Dobrev2007Ring] Thm 1: `⌊n/4⌋ (⌊log₂ ⌊n/4⌋⌋ − 1)` moves for
every protocol on the oriented ring and every team) applies to it directly.  Knowing the map
does not help against it: Theorem 1 is per protocol on the one ring.  The moves are counted the
same way (`mv_eq_movesBefore'`, engine finding E6).  `c = 64`, the ring of `max N 64 + 1` nodes.

**The `O` half** is the algorithm of `Lemmas/MapLogAlgo.lean` ([Dobrev2006Searching] Algorithms
3-4, `Papers.BlackHoleMapLogMoves.logProtocolCoded`, at most `2 (log₂ n + 2)(16 n + 16)` moves).

**Shared lemmas (hub task 457).**  `ringInst`, `admitted`, `logAlgo`, `logAlgo_solves`,
`moveBound`, `logAlgo_cost`, `moveBound_le` and `claim_log` are `Lemmas/MapLogAlgo.lean`, and
`arith` is `Lemmas/RingLowerArith.lean`, all re-exported here under their old names;
`mv_eq_movesBefore'` is a one-line alias of `RingLowerArith.mv_eq_movesBefore`.  `cost_lower`
and the body of `lb_async_map_time` still repeat `Rows/TokensMap.lean` (owned by the unfinished
tokens-map work).

Deviations relied on: none for the `Ω` half (E2: memory and whiteboards are not measured, so
the lower bound holds for agents with unbounded whiteboards, a fortiori for the paper's; E3:
agents with identifiers, stronger than the paper's).  Upper half: E2 (whiteboard size not
certified).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedMapLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/- The old names of the declarations moved to `Lemmas/MapLogAlgo.lean` and
`Lemmas/RingLowerArith.lean` (hub task 457). -/
export MobilityMatters.Survey.BlackHoleSearch.MapLogAlgo (ringInst admitted logAlgo logAlgo_solves
  moveBound logAlgo_cost moveBound_le claim_log)
export MobilityMatters.Survey.BlackHoleSearch.RingLowerArith (arith)

/-- **Non-vacuity**: the two-agent algorithm solves every admitted instance and has a uniform
bound on its cost on each, so the lower bound constrains an algorithm that meets the goal. -/
theorem lb_nonvacuous :
    ∃ alg : model_async_map.Algo, (∀ w, model_async_map.admits alg w →
      model_async_map.Solves alg w) ∧ ∀ w, model_async_map.timeBounded alg w :=
  ⟨(logAlgo : Algo axes_async_map), fun w _ => logAlgo_solves w,
    fun w => ⟨_, logAlgo_cost w⟩⟩

/-! ## The lower half -/

/-- The papers' count of moves is the assembler's: the old name of
`RingLowerArith.mv_eq_movesBefore` (hub tasks 457, 614). -/
alias mv_eq_movesBefore' := RingLowerArith.mv_eq_movesBefore

/-- **The cost lower bound on the rings** ([Dobrev2007Ring], Theorem 1, through
`BlackHoleRingLower.lower_bound`): an algorithm of the variant solving the ring of `m + 1` nodes,
with a uniform bound on its cost there, has cost at least `⌊n/4⌋ (⌊log₂ ⌊n/4⌋⌋ − 1)` on it,
`n = m + 1`, whatever its team (the protocol it plays there is a protocol of the papers' model). -/
theorem cost_lower (alg : Algo axes_async_map) (m : ℕ) (hm : 2 ≤ m)
    (hsol : SolvesAt axes_async_map alg (ringInst m hm))
    (hb : ∃ c, CostBound axes_async_map alg (ringInst m hm) c) :
    ((m + 1) / 4) * (Nat.log 2 ((m + 1) / 4) - 1) ≤
      cost axes_async_map alg (ringInst m hm) := by
  classical
  have hn : 3 ≤ m + 1 := by omega
  have hcost : cost axes_async_map alg (ringInst m hm) = Nat.find hb := by
    unfold cost
    split_ifs with h1
    · rfl
    · exact absurd (admitted _) h1
  have hspec := Nat.find_spec hb
  rw [← hcost] at hspec
  have hspec' : ∀ b : ZMod (m + 1), b ≠ 0 → ∀ σ : ℕ → Fin (team axes_async_map alg) × Bool,
      Fair σ → ∃ T, Solved (Papers.BlackHoleRingLower.RN hn) b
          (run (Papers.BlackHoleRingLower.RN hn) b 0 (proto axes_async_map alg (ringInst m hm))
            σ T) ∧
        movesBefore (Papers.BlackHoleRingLower.RN hn) b 0
            (proto axes_async_map alg (ringInst m hm)) σ T ≤
          cost axes_async_map alg (ringInst m hm) := hspec
  have hmv : ∀ b : ZMod (m + 1), b ≠ 0 → ∀ σ : ℕ → Fin (team axes_async_map alg) × Bool,
      Fair σ → ∃ T, Solved (Papers.BlackHoleRingLower.RN hn) b
          (run (Papers.BlackHoleRingLower.RN hn) b 0 (proto axes_async_map alg (ringInst m hm))
            σ T) ∧
        Papers.BlackHoleRingLower.mv (Papers.BlackHoleRingLower.RN hn) b 0
            (proto axes_async_map alg (ringInst m hm)) σ T ≤
          cost axes_async_map alg (ringInst m hm) := by
    intro b hb0 σ hσ
    obtain ⟨T, hT, hle⟩ := hspec' b hb0 σ hσ
    exact ⟨T, hT, (mv_eq_movesBefore' _ _ _ _ _ T).trans_le hle⟩
  have hsolve : ∀ b : ZMod (m + 1), b ≠ 0 →
      Solves (Papers.BlackHoleRingTwoAgents.ringL (m + 1) hn Papers.BlackHoleRingLower.lab0) 0 b
        (proto axes_async_map alg (ringInst m hm)) (team axes_async_map alg) :=
    fun b hb0 => hsol b hb0
  exact Papers.BlackHoleRingLower.lower_bound hn _ hsolve _ hmv

/-- **`Ω(n log n)` moves over `model_async_map`** ([Dobrev2006Searching] Thm 5.3 via
[Dobrev2007Ring] Thm 1): for every algorithm of the variant solving every admitted instance,
whatever its team, the constant `64` and, for every `N`, the oriented ring of `max N 64 + 1`
nodes. -/
theorem lb_async_map_time :
    MobilityMatters.Formalization.NeedsOmegaTimeT model_async_map
      (fun w => model_async_map.size w * Nat.log2 (model_async_map.size w)) := by
  intro alg hsol
  refine ⟨64, by norm_num, fun N => ?_⟩
  have hm : 2 ≤ max N 64 := le_trans (by norm_num) (le_max_right N 64)
  refine ⟨ringInst (max N 64) hm, admitted _, trivial, ?_, ?_⟩
  · change N ≤ (max N 64 + 1) * Nat.log2 (max N 64 + 1)
    have hL : 1 ≤ Nat.log2 (max N 64 + 1) :=
      (Nat.le_log2 (by omega)).2 (by have := le_max_right N 64; omega)
    have := Nat.le_mul_of_pos_right (max N 64 + 1) hL
    have := le_max_left N 64
    omega
  · by_cases htb : ∃ c, CostBound axes_async_map alg (ringInst (max N 64) hm) c
    · right
      have h1 := cost_lower alg (max N 64) hm (hsol _ (admitted _) trivial) htb
      have h2 := arith (max N 64 + 1) (by have := le_max_right N 64; omega)
      change (max N 64 + 1) * Nat.log2 (max N 64 + 1) ≤
        64 * cost axes_async_map alg (ringInst (max N 64) hm) + 64
      omega
    · left
      exact htb

/-- **The survey's optimality of the time for `async-map`: `Θ(n log n)` moves** — the form the
row `obligation_optimal_time_async_map` is to take: upper half `claim_log` (two agents,
[Dobrev2006Searching] Thm 5.3), lower half `lb_async_map_time` ([Dobrev2007Ring] Thm 1). -/
theorem optimal_time_async_map_theta :
    MobilityMatters.Formalization.ThetaBoundTimeT model_async_map (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite
      (Bound.bigO (fun w => model_async_map.size w * Nat.log2 (model_async_map.size w)))
      (fun w => model_async_map.size w * Nat.log2 (model_async_map.size w)) :=
  ⟨claim_log, lb_async_map_time⟩

end MobilityMatters.Survey.BlackHoleSearch.GeneratedMapLower
