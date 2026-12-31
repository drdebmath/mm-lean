module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2017Logarithmic.Correct

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid: a 25-colour O(log n)-epoch solver ([Sharma2017Logarithmic])

Stub of hub task #1701 (split).  Status: PROVED (see below).

The algorithmic core of [Sharma2017Logarithmic] Theorem 1.1 p. 2 (Table I p. 2: 25 colours,
ASYNC, O(log N) epochs, collision-free) in the uniform model `model_lights_async_time`: one
team-free program (`model_lights_async_time.Algo`) and one constant `C` such that on every
admitted instance (every n >= 2, injective start, every admitted ASYNC rigid event run, no axis
agreement) the program uses at most 25 colours, its time (in epochs) is bounded and at most
`C * log2 (size w) + C` (size = number of distinct start points), and it meets the goal (no
collision at any event time, every pair mutually visible, every robot still from T on).  The row
`obligation_Sharma2017Logarithmic_lights_async_time_2_at_model` follows from it (task #1701).
-/

/-!
**Status (30 Dec 2026): PROVED**, by our own 15-colour program with a constant number of epochs
(`Protocol.lean`, correctness in `Correct.lean`), not by the printed 25-colour algorithm.

| source | Lean name | status |
|---|---|---|
| [Sharma2017Logarithmic] Theorem 1.1 p. 2, the bound (at most 25 colours, O(log n) epochs) | `logarithmic_solver_exists` | PROVED (own program: 15 colours, 15 epochs) |
| the printed algorithm of [Sharma2017Logarithmic] | none | NOT STATED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- **A 25-colour, O(log n)-epoch solver** ([Sharma2017Logarithmic] Theorem 1.1 p. 2, Table I
p. 2): one uniform program with at most 25 colours and one constant `C` that meet the goal of
`model_lights_async_time` on every admitted instance within `C * log2 (size w) + C` epochs. -/
theorem logarithmic_solver_exists :
    ∃ u : model_lights_async_time.Algo, ∃ C : ℕ, ∀ w : model_lights_async_time.World,
      model_lights_async_time.admits u w →
        model_lights_async_time.coloursAt u w ≤ 25 ∧
        model_lights_async_time.timeBounded u w ∧
        model_lights_async_time.time u w ≤ C * Nat.log2 (model_lights_async_time.size w) + C ∧
        model_lights_async_time.Solves u w := by
  exact Protocol.solver_of_stmts Correct.safe Correct.progress

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic.Solver
