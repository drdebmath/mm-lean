module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.TokensMap
public import MobilityMatters.Survey.BlackHoleSearch.TokensMapLogMoves
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.RingLowerArith

@[expose] public section

/-!
# Black hole search, `tokens-map`: the two time rows over the generated model

Hub task 401.  The variant `tokens_map` (asynchronous agents with the map, tokens instead of
whiteboards, simple 2-connected graphs, cost = moves), model `Models.model_tokens_map`; the
readings and deviations are those of the accepted audit, hub task 173 (commit `5dd6379b`).

| source | Lean name | status |
|---|---|---|
| [Flocchini2012PingPong] Thms 3-4 (pp. 17-20): 2 agents, `Θ(n log n)` moves (row `Flocchini2012PingPong_tokens_map_0`, the `O` claim) | `obligation_Flocchini2012PingPong_tokens_map_0` | PROVED for the row as generated, over the model's counted, stackable tokens (`τ = 42` per agent, E10), through `TokensMapLogMoves.two_agents_log_moves` (hub tasks 450, 452); the paper's one-pebble budget is NOT STATED (TM1), and the program is the library's own, after [Dobrev2006Searching] §5, not the paper's PingPong |
| survey optimality of `time` ("Same as with whiteboards"), restated `Θ(n log n)` (TM4): upper half | `claim_log` (shared with the row above) | PROVED, with the same token caveat (E10) |
| [Flocchini2012PingPong] p. 22 → [Dobrev2006Searching] Thm 5.3 → [Dobrev2007Ring] Thm 1: `Ω(n log n)` moves on rings | `omega_log` (via `Papers.BlackHoleRingLower.lower_bound`) | PROVED |
| `obligation_optimal_time_tokens_map` | `obligation_optimal_time_tokens_map` | PROVED (`⟨claim_log, omega_log⟩`), upper half with the same token caveat (E10) |

**The `Ω` half** (`omega_log`): the oriented rings `ringL (m+1) _ lab0` with home base `0` are
simple 2-connected graphs, hence instances of the model (`ringInst`, engine finding E7); the
protocol an algorithm of the variant plays there, `tokenize .async τ (alg.P w)`, is a protocol of
the papers' asynchronous model (states and whiteboards `ℕ`), so [Dobrev2007Ring] Theorem 1 in the
form `BlackHoleRingLower.lower_bound` (`⌊n/4⌋ (⌊log₂ ⌊n/4⌋⌋ − 1)` moves, for every protocol and
team) applies to it directly; the moves are counted the same way (`RingLowerArith.mv_eq_movesBefore`).  No
deviation is needed for this half: the model's token agents (stackable, counted, unbudgeted
tokens, E10; distinct identifiers, E3) are stronger than the paper's, so the lower bound holds
a fortiori for the paper's agents.

**The `O` half** (`claim_log`) reads two agents and the `C · n log₂ n + C` move bound of the
theorem `TokensMapLogMoves.two_agents_log_moves`.  Deviations it relies on: E10 (the token
budget per agent is the algorithm's constant, tokens stackable and counted: a proof does not
certify the paper's one-pebble result, hence the tracker's "pebble budget not stated", TM1) and
E3 (agents with identifiers).  Goal and cost as audited: `Solved`, moves before the goal, worst
case over the black hole and the fair schedules (E6).

The count of moves and the arithmetic of the `Ω` half are the shared glue of
`Lemmas/RingLowerArith.lean` (hub task 457).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.RowsTokensMap

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## The rings, as instances of the model -/

/-- The oriented ring of `m + 1 ≥ 3` nodes (`ringL`, port `0` clockwise), home base `0`, as an
instance of the model: a simple 2-connected graph. -/
def ringInst (m : ℕ) (hm : 2 ≤ m) : GraphInst where
  n := m + 1
  D := 2
  G := Papers.BlackHoleRingTwoAgents.ringL (m + 1) (by omega) Papers.BlackHoleRingLower.lab0
  h := 0
  noLoops := Papers.BlackHoleRingTwoAgents.ringL_noLoops (by omega) _
  twoConnected := Papers.BlackHoleRingTwoAgents.ringL_twoConnected (by omega) _

/-! ## The upper half -/

/-- Every instance of the variant is admitted (the agents have a map, no sense of direction). -/
theorem admitted (w : World axes_tokens_map.topology) : Admitted axes_tokens_map w := by
  intro h; exact absurd h (by decide)

/-- **The claim `ClaimT (atMost 2) finite finite (bigO (n log₂ n))`** over `model_tokens_map`,
from the two-agent `O(n log n)` algorithm of `TokensMapLogMoves.two_agents_log_moves`. -/
theorem claim_log :
    ClaimT model_tokens_map (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => (model_tokens_map.size w * Nat.log2 (model_tokens_map.size w)))) := by
  classical
  obtain ⟨alg, hk, C, hC⟩ := TokensMapLogMoves.two_agents_log_moves
  refine MobilityMatters.Formalization.Claim.claimT_of_admitted
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  refine ⟨(alg : Algo axes_tokens_map), fun _ => le_of_eq hk, trivial, trivial,
    ⟨⟨C, fun w => ?_⟩, fun w _ => ⟨_, (hC w).2⟩⟩,
    ⟨ringInst 2 le_rfl, admitted _⟩, fun w _ => (hC w).1⟩
  exact cost_le axes_tokens_map alg w _ (hC w).2

/-! ## The lower half -/

/-- **The cost lower bound on the rings** ([Dobrev2007Ring], Theorem 1, through
`BlackHoleRingLower.lower_bound`): an algorithm of the variant solving the ring of `m + 1` nodes,
with a uniform bound on its cost there, has cost at least `⌊n/4⌋ (⌊log₂ ⌊n/4⌋⌋ − 1)` on it,
`n = m + 1`, whatever its team and its tokens (the token game is a protocol of the papers' model). -/
theorem cost_lower (alg : Algo axes_tokens_map) (m : ℕ) (hm : 2 ≤ m)
    (hsol : SolvesAt axes_tokens_map alg (ringInst m hm))
    (hb : ∃ c, CostBound axes_tokens_map alg (ringInst m hm) c) :
    ((m + 1) / 4) * (Nat.log 2 ((m + 1) / 4) - 1) ≤
      cost axes_tokens_map alg (ringInst m hm) := by
  classical
  have hn : 3 ≤ m + 1 := by omega
  have hcost : cost axes_tokens_map alg (ringInst m hm) = Nat.find hb := by
    unfold cost
    split_ifs with h1
    · rfl
    · exact absurd (admitted _) h1
  have hspec := Nat.find_spec hb
  rw [← hcost] at hspec
  have hspec' : ∀ b : ZMod (m + 1), b ≠ 0 → ∀ σ : ℕ → Fin (team axes_tokens_map alg) × Bool,
      Fair σ → ∃ T, Solved (Papers.BlackHoleRingLower.RN hn) b
          (run (Papers.BlackHoleRingLower.RN hn) b 0 (proto axes_tokens_map alg (ringInst m hm))
            σ T) ∧
        movesBefore (Papers.BlackHoleRingLower.RN hn) b 0
            (proto axes_tokens_map alg (ringInst m hm)) σ T ≤
          cost axes_tokens_map alg (ringInst m hm) := hspec
  have hmv : ∀ b : ZMod (m + 1), b ≠ 0 → ∀ σ : ℕ → Fin (team axes_tokens_map alg) × Bool,
      Fair σ → ∃ T, Solved (Papers.BlackHoleRingLower.RN hn) b
          (run (Papers.BlackHoleRingLower.RN hn) b 0 (proto axes_tokens_map alg (ringInst m hm))
            σ T) ∧
        Papers.BlackHoleRingLower.mv (Papers.BlackHoleRingLower.RN hn) b 0
            (proto axes_tokens_map alg (ringInst m hm)) σ T ≤
          cost axes_tokens_map alg (ringInst m hm) := by
    intro b hb0 σ hσ
    obtain ⟨T, hT, hle⟩ := hspec' b hb0 σ hσ
    exact ⟨T, hT, (RingLowerArith.mv_eq_movesBefore _ _ _ _ _ T).trans_le hle⟩
  have hsolve : ∀ b : ZMod (m + 1), b ≠ 0 →
      Solves (Papers.BlackHoleRingTwoAgents.ringL (m + 1) hn Papers.BlackHoleRingLower.lab0) 0 b
        (proto axes_tokens_map alg (ringInst m hm)) (team axes_tokens_map alg) :=
    fun b hb0 => hsol b hb0
  exact Papers.BlackHoleRingLower.lower_bound hn _ hsolve _ hmv

/-- **`Ω(n log n)` moves over `model_tokens_map`** (the `Ω` half of the `Θ`): for every algorithm
of the variant solving every instance, the constant `64` and, for every `N`, the oriented ring of
`max N 64 + 1` nodes. -/
theorem omega_log :
    NeedsOmegaTimeT model_tokens_map
      (fun w => (model_tokens_map.size w * Nat.log2 (model_tokens_map.size w))) := by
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
  · by_cases htb : ∃ c, CostBound axes_tokens_map alg (ringInst (max N 64) hm) c
    · right
      have h1 := cost_lower alg (max N 64) hm (hsol _ (admitted _) trivial) htb
      have h2 := RingLowerArith.arith (max N 64 + 1) (by have := le_max_right N 64; omega)
      change (max N 64 + 1) * Nat.log2 (max N 64 + 1) ≤
        64 * cost axes_tokens_map alg (ringInst (max N 64) hm) + 64
      omega
    · left
      exact htb

/-! ## The rows -/

/-- **[Flocchini2012PingPong] over `model_tokens_map`: two agents, `O(n log n)` moves.**
The tokens are the model's (counted, stackable, `42` per agent): the paper's budget of one pebble
per agent is not stated (E10, TM1). -/
theorem obligation_Flocchini2012PingPong_tokens_map_0 :
    Claims.black_hole_search.obligation_Flocchini2012PingPong_tokens_map_0 model_tokens_map
      model_tokens_map_assumptions :=
  claim_log

/-- **The optimality of the time over `model_tokens_map`: `Θ(n log n)` moves.**  The upper half
is `claim_log`, the `Ω` half `omega_log` ([Dobrev2007Ring] Thm 1). -/
theorem obligation_optimal_time_tokens_map :
    Claims.black_hole_search.obligation_optimal_time_tokens_map model_tokens_map
      model_tokens_map_assumptions :=
  ⟨claim_log, omega_log⟩

end MobilityMatters.Survey.BlackHoleSearch.RowsTokensMap
