module

public import MobilityMatters.Papers.BlackHoleRingDivide
public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncRing
public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.AsyncRing

@[expose] public section

/-!
# Black hole search on a ring: `O(n log n)` moves over the generated model

The generated model of `async-ring` (`Models.model_async_ring`): asynchronous agents with
whiteboards that know `n`, on the `n`-cycle with **every** port labelling (oriented or not),
starting at a home base.  Its cost (`Assemble.BlackHole.cost`) is the number of moves, as the
least uniform bound over the positions of the black hole and the fair schedules on the moves
made before a solved configuration.

[Dobrev2007Ring], Theorem 2 (Algorithm DIVIDE): two co-located agents locate the black hole
with `2 n log n + O(n)` moves.  This file proves it over the generated model, with the
explicit constant `C = 5`:

| statement | theorem |
|---|---|
| two agents solve every instance | `divideAlgo_solves` |
| every fair run is solved after at most `2 n ⌊log₂ n⌋ + 5 n + 5` moves | `divideAlgo_cost` |
| the cost is at most `2 n ⌊log₂ n⌋ + 5 n + 5` | `divideAlgo_cost_le` |
| `Dobrev2007Ring_async_ring_0`: 2 agents, `2 n log₂ n + C n + C` moves | `result_async_ring_divide` |

The protocol is the symmetric DIVIDE of `Papers/BlackHoleRingDivide.lean`
(`divideProtocolCoded`): each agent explores its own side by cautious walk up to its quota;
the agent that completes its quota walks to the partner's frontier, halves the unexplored arc
there (the partner's new quota on the whiteboard), and walks back.  The bound is
`3 (n - 1) + 2 n (1 + ⌈log₂ ⌈(n - 1)/2⌉⌉)`: `3` moves per explored node, and at most `2n`
moves per halving.  It is the paper's leading term `2 n log n`; `log` is `⌊log₂⌋`
(`Nat.log 2`, equal to `Nat.log2`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedRingDivide

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Papers.BlackHoleRingDivide (divideProtocolCoded divide_coded_moves
  divide_coded_solves)

/-- A protocol that waits for ever (used off the rings, `D ≠ 2`, where no instance lives). -/
def waitP (D : ℕ) : Protocol ℕ ℕ D where
  init _ := 0
  board0 := 0
  act s v := (s, v.board, .wait)

/-- **The two-agent algorithm DIVIDE**: on two ports, the coded DIVIDE protocol of the
size. -/
noncomputable def divideAlgo : KnownAlgo .async where
  P n D := if h : D = 2 then h ▸ divideProtocolCoded n else waitP D
  k := 2

/-- **Two agents running DIVIDE solve every ring instance of the generated model.** -/
theorem divideAlgo_solves (w : RingInst) :
    SolvesAt axes_async_ring (divideAlgo : Algo axes_async_ring) w := by
  intro b hb
  exact divide_coded_solves w.n w.hn w.lab w.h b hb

/-- The paper file's count of moves is the assembler's. -/
theorem movesBefore_eq {V : Type*} {D k : ℕ} {S W : Type*} (N : Net V D) (b h : V)
    (P : Protocol S W D) (σ : ℕ → Fin k × Bool) (T : ℕ) :
    Papers.BlackHoleRingDivide.movesBefore N b h P σ T = movesBefore N b h P σ T := rfl

/-- **DIVIDE is cheap**: on every ring instance, every fair run is solved after at most
`2 n ⌊log₂ n⌋ + 5 n + 5` moves (`divide_coded_moves`). -/
theorem divideAlgo_cost (w : RingInst) :
    CostBound axes_async_ring (divideAlgo : Algo axes_async_ring) w
      (2 * w.n * Nat.log 2 w.n + 5 * w.n + 5) := by
  change ∀ b : ZMod w.n, b ≠ w.h → ∀ σ : ℕ → Fin 2 × Bool, Fair σ →
    ∃ T, Solved (net (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab)) b
        (run (net (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab)) b w.h
          (divideProtocolCoded w.n) σ T) ∧
      movesBefore (net (Papers.BlackHoleRingTwoAgents.ringL w.n w.hn w.lab)) b w.h
        (divideProtocolCoded w.n) σ T ≤ 2 * w.n * Nat.log 2 w.n + 5 * w.n + 5
  intro b hb σ hσ
  obtain ⟨T, hT, hm⟩ := divide_coded_moves w.n w.hn w.lab w.h b hb σ hσ
  rw [movesBefore_eq] at hm
  exact ⟨T, hT, le_trans hm (Nat.le_add_right _ _)⟩

/-- **The cost of DIVIDE** on a ring of `n` nodes is at most `2 n ⌊log₂ n⌋ + 5 n + 5`. -/
theorem divideAlgo_cost_le (w : RingInst) :
    cost axes_async_ring (divideAlgo : Algo axes_async_ring) w ≤
      2 * w.n * Nat.log 2 w.n + 5 * w.n + 5 :=
  cost_le _ _ _ _ (divideAlgo_cost w)

/-- **The survey's result [Dobrev2007Ring] for `async-ring`: two agents, at most
`2 n log₂ n + C n + C` moves — PROVED in the generated model**, with `C = 5` (the model's cost
is the number of moves, against every fair schedule, on every port labelling of the ring). -/
theorem result_async_ring_divide :
    Claims.black_hole_search.obligation_Dobrev2007Ring_async_ring_0 model_async_ring
      model_async_ring_assumptions := by
  refine ⟨5, MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) ?_⟩
  refine ⟨(divideAlgo : Algo axes_async_ring), fun _ => le_rfl, trivial, trivial,
    ⟨fun w => ?_, fun w _ => ⟨_, divideAlgo_cost w⟩⟩,
    ⟨(⟨3, le_rfl, fun _ => 0, 0, fun _ => 0⟩ : RingInst), fun h => by cases h⟩,
    fun w _ => divideAlgo_solves w⟩
  change cost axes_async_ring (divideAlgo : Algo axes_async_ring) w ≤
    2 * w.n * Nat.log2 w.n + 5 * w.n + 5
  rw [Nat.log2_eq_log_two]
  exact divideAlgo_cost_le w

#print axioms divideAlgo_solves
#print axioms divideAlgo_cost
#print axioms result_async_ring_divide

end MobilityMatters.Survey.BlackHoleSearch.GeneratedRingDivide
