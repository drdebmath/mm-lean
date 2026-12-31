module

public import MobilityMatters.Survey.MutualVisibility.Rows.Lights.Sharma2016Complete.ProtocolTwo

@[expose] public section

/-!
# Mutual visibility, Lights SSYNC rigid: a twelve-colour, constant-time solver ([Sharma2016Complete])

Hub task 1918 (piece of 918).  Status: PROVED, with our own five-colour program of `ProtocolTwo.lean`
(hub task 7005), not the printed one; its target function is chosen by transfinite recursion and is
NOT COMPUTABLE (`model_lights` sets no computability condition).

The algorithmic core of [Sharma2016Complete] Theorem 5 p. 344 (Theorem 1 p. 329) in the uniform
model `model_lights`: one team-free program (`model_lights.Algo`) and one constant `C` such that
on every admitted instance (every team n >= 2, injective start, every admitted fair SSYNC run,
frames re-chosen per Look, rigid moves) the program uses at most 12 colours, meets the goal
(collision-free, eventually every pair mutually visible, positions stationary from some round
on: `StoppedFrom`), its time is bounded and at most `C` (the source: 13 rounds, so O(1) epochs).
The goal reads weak termination (finding PE-weak-termination, engine task #1405): the program
must keep every robot still once the configuration is final.  The rows
`obligation_Sharma2016Complete_lights_1_at_model` and `obligation_optimal_time_lights_upper_at_model`
follow from it (task #918, `Rows/LightsRemaining.lean`).
-/

namespace MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- **A twelve-colour, constant-time solver** ([Sharma2016Complete] Theorem 5 p. 344): one
uniform program with at most 12 colours and one time constant `C` that meets the goal of
`model_lights` on every admitted instance within time `C`. -/
theorem twelve_colour_solver_exists :
    ∃ u : model_lights.Algo, ∃ C : ℕ, ∀ w : model_lights.World,
      model_lights.admits u w →
        model_lights.coloursAt u w ≤ 12 ∧ model_lights.Solves u w ∧
        model_lights.timeBounded u w ∧ model_lights.time u w ≤ C :=
  ProtocolTwo.solver_exists

end MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.Solver
