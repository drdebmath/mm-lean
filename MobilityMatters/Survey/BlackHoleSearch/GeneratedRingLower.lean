module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedRingDivide
public import MobilityMatters.Papers.BlackHoleRingLower
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.RingLowerArith

@[expose] public section

/-!
# Black hole search on a ring: `Θ(n log n)` moves over the generated model

The generated model of `async-ring` (`Models.model_async_ring`): asynchronous agents with
whiteboards that know `n`, on the `n`-cycle with every port labelling, starting at a home
base.  Its cost (`Assemble.BlackHole.cost`) is the number of moves, as the least uniform
bound, over the positions of the black hole and the fair schedules, on the moves made before
a solved configuration (`0` when there is no uniform bound, and then `timeBounded` fails).

| source / statement | Lean name | status |
|---|---|---|
| the papers' count of moves is the assembler's (glue) | `mv_eq_movesBefore` (= `RingLowerArith.mv_eq_movesBefore`) | PROVED |
| [Dobrev2007Ring] Thm 1: every algorithm solving every instance needs `⌊n/4⌋(⌊log₂⌊n/4⌋⌋ − 1)` moves on the oriented ring of `n` nodes | `cost_lower` | PROVED |
| `lb_Dobrev2007Ring_async_ring_1`: `Ω(n log n)` moves | `lb_async_ring_time` | PROVED |
| `optimal_time_async_ring`: `Θ(n log n)` moves | `optimal_time_async_ring` | PROVED |

**The quantifiers.**  `NeedsOmegaTime M f`: for every algorithm that solves every admitted
instance there are `c > 0` and, for every `N`, an admitted instance of size `≥ N` on which the
algorithm has no uniform time bound or `f ≤ c · time + c`.  The algorithm fixes its team
(`KnownAlgo.k`), and the proof works for every team: `c = 64` is the same for all
algorithms, so the bound holds "whatever the number of agents" ([Dobrev2007Ring], Theorem 1).
The instance is the oriented ring of `max N 64` nodes, home base `0`.  Every instance of the
variant is admitted (its knowledge is `none`).

**Non-vacuity.**  The lower bound is not vacuous: DIVIDE (`GeneratedRingDivide.divideAlgo`)
solves every instance (`divideAlgo_solves`) with a uniform bound on its cost on each
(`divideAlgo_timeBounded`), so the model has algorithms meeting the goal, with finite cost,
and the bound constrains them (`lb_nonvacuous`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedRingLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Survey.BlackHoleSearch.GeneratedRingDivide

/- The papers' count of moves is the assembler's (`mv_eq_movesBefore`) and the arithmetic of the
bound (`arith`): the one copy is `Lemmas/RingLowerArith.lean` (hub task 457), re-exported here
under the old names. -/
export MobilityMatters.Survey.BlackHoleSearch.RingLowerArith (mv_eq_movesBefore arith)

/-- The oriented ring of `n ≥ 3` nodes with home base `0`, as an instance of the model. -/
def orientedRing (n : ℕ) (hn : 3 ≤ n) : World axes_async_ring.topology :=
  (⟨n, hn, Papers.BlackHoleRingLower.lab0, 0, fun _ => 0⟩ : RingInst)

/-- Every instance of the variant is admitted (its agents have no sense of direction). -/
theorem admitted (w : World axes_async_ring.topology) : Admitted axes_async_ring w := by
  intro h; exact absurd h (by decide)

/-- **The cost lower bound in the generated model**: an algorithm solving every instance, with
a uniform bound on its cost on the oriented ring of `n` nodes, has cost at least
`⌊n/4⌋ (⌊log₂ ⌊n/4⌋⌋ − 1)` there — whatever its team. -/
theorem cost_lower (alg : KnownAlgo .async)
    (hsol : ∀ w, SolvesAt axes_async_ring (alg : Algo axes_async_ring) w) (n : ℕ) (hn : 3 ≤ n)
    (hb : ∃ m, CostBound axes_async_ring (alg : Algo axes_async_ring) (orientedRing n hn) m) :
    (n / 4) * (Nat.log 2 (n / 4) - 1) ≤
      cost axes_async_ring (alg : Algo axes_async_ring) (orientedRing n hn) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hcost : cost axes_async_ring (alg : Algo axes_async_ring) (orientedRing n hn) =
      Nat.find hb := by
    unfold cost
    split_ifs with h1
    · rfl
    · exact absurd (admitted _) h1
  have hspec := Nat.find_spec hb
  rw [← hcost] at hspec
  have hspec' : ∀ b : ZMod n, b ≠ 0 → ∀ σ : ℕ → Fin alg.k × Bool, Fair σ →
      ∃ T, Solved (Papers.BlackHoleRingLower.RN hn) b
          (run (Papers.BlackHoleRingLower.RN hn) b 0 (alg.P n 2) σ T) ∧
        movesBefore (Papers.BlackHoleRingLower.RN hn) b 0 (alg.P n 2) σ T ≤
          cost axes_async_ring (alg : Algo axes_async_ring) (orientedRing n hn) := hspec
  have hm : ∀ b : ZMod n, b ≠ 0 → ∀ σ : ℕ → Fin alg.k × Bool, Fair σ →
      ∃ T, Solved (Papers.BlackHoleRingLower.RN hn) b
          (run (Papers.BlackHoleRingLower.RN hn) b 0 (alg.P n 2) σ T) ∧
        Papers.BlackHoleRingLower.mv (Papers.BlackHoleRingLower.RN hn) b 0 (alg.P n 2) σ T ≤
          cost axes_async_ring (alg : Algo axes_async_ring) (orientedRing n hn) := by
    intro b hb0 σ hσ
    obtain ⟨T, hT, hle⟩ := hspec' b hb0 σ hσ
    exact ⟨T, hT, (mv_eq_movesBefore _ _ _ _ _ T).trans_le hle⟩
  have hsolve : ∀ b : ZMod n, b ≠ 0 →
      Solves (Papers.BlackHoleRingTwoAgents.ringL n hn Papers.BlackHoleRingLower.lab0) 0 b
        (alg.P n 2) alg.k :=
    fun b hb0 => hsol (orientedRing n hn) b hb0
  exact Papers.BlackHoleRingLower.lower_bound hn (alg.P n 2) hsolve _ hm

/-- **The survey's lower bound [Dobrev2007Ring] for `async-ring`: `Ω(n log n)` moves —
PROVED in the generated model** ([Dobrev2007Ring], Theorem 1): for every algorithm solving
every instance, whatever its team, the constant `c = 64` and, for every `N`, the oriented ring
of `max N 64` nodes. -/
theorem lb_async_ring_time :
    Claims.black_hole_search.obligation_lb_Dobrev2007Ring_async_ring_1 model_async_ring
      model_async_ring_assumptions := by
  intro alg hsol
  refine ⟨64, by norm_num, fun N => ?_⟩
  have hn : 3 ≤ max N 64 := le_trans (by norm_num) (le_max_right N 64)
  refine ⟨orientedRing (max N 64) hn, admitted _, le_max_left N 64, ?_⟩
  by_cases htb : ∃ m, CostBound axes_async_ring alg (orientedRing (max N 64) hn) m
  · right
    have h1 := cost_lower (alg : KnownAlgo .async) (fun w => hsol w (admitted w)) _ hn htb
    have h2 := arith (max N 64) (le_max_right N 64)
    change max N 64 * Nat.log2 (max N 64) ≤
      64 * cost axes_async_ring alg (orientedRing (max N 64) hn) + 64
    omega
  · left
    exact htb

/-- DIVIDE has a uniform bound on its cost on every instance. -/
theorem divideAlgo_timeBounded (w : RingInst) :
    model_async_ring.timeBounded (divideAlgo : Algo axes_async_ring) w :=
  ⟨_, divideAlgo_cost w⟩

/-- **The lower bound is not vacuous**: the model has an algorithm (DIVIDE, two agents) that
solves every instance with a uniform bound on its cost on each. -/
theorem lb_nonvacuous :
    ∃ alg : model_async_ring.Algo, (∀ w, model_async_ring.admits alg w →
      model_async_ring.Solves alg w) ∧ ∀ w, model_async_ring.timeBounded alg w :=
  ⟨(divideAlgo : Algo axes_async_ring), fun w _ => divideAlgo_solves w, divideAlgo_timeBounded⟩

/-- **The survey's optimality of the time for `async-ring`: `Θ(n log n)` moves — PROVED in the
generated model.**  The upper half is DIVIDE (two agents, at most
`2 n ⌊log₂ n⌋ + 5 n + 5 ≤ 7 n log₂ n + 7` moves on every instance); the lower half is
`lb_async_ring_time`. -/
theorem optimal_time_async_ring :
    Claims.black_hole_search.obligation_optimal_time_async_ring model_async_ring
      model_async_ring_assumptions := by
  refine ⟨MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ _ => by rfl)
    (fun _ _ _ => rfl) ⟨(divideAlgo : Algo axes_async_ring), fun _ => le_rfl, trivial, trivial,
    ⟨⟨7, fun w => ?_⟩, fun w _ => divideAlgo_timeBounded w⟩,
    ⟨⟨3, le_rfl, fun _ => 0, 0, fun _ => 0⟩, fun h => nomatch h⟩, fun w _ => divideAlgo_solves w⟩,
    NeedsOmegaTime.toT ?_ lb_async_ring_time⟩
  change cost axes_async_ring (divideAlgo : Algo axes_async_ring) w ≤
    7 * (w.n * Nat.log2 w.n) + 7
  rw [Nat.log2_eq_log_two]
  have h1 := divideAlgo_cost_le w
  have hL : 1 ≤ Nat.log 2 w.n := Nat.log_pos (by norm_num) (by have := w.hn; omega)
  have : w.n ≤ w.n * Nat.log 2 w.n := Nat.le_mul_of_pos_right _ hL
  nlinarith
  -- the bound `n log n` grows with the size
  intro N
  refine ⟨N + 2, fun w hw => ?_⟩
  show N ≤ model_async_ring.size w * Nat.log2 (model_async_ring.size w)
  have h1 : 1 ≤ Nat.log2 (model_async_ring.size w) := (Nat.le_log2 (by omega)).2 (by omega)
  nlinarith

#print axioms mv_eq_movesBefore
#print axioms cost_lower
#print axioms lb_async_ring_time
#print axioms lb_nonvacuous
#print axioms optimal_time_async_ring

end MobilityMatters.Survey.BlackHoleSearch.GeneratedRingLower
