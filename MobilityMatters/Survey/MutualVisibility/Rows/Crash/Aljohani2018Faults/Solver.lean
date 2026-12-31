module

public import MobilityMatters.Survey.MutualVisibility.Models.Crash
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.Solves

@[expose] public section

/-!
# Mutual visibility, variant `crash`: a three-colour crash-tolerant solver ([Aljohani2018Faults])

Hub task #1720, split from #1717.

The core of [Aljohani2018Faults] Theorem 1.1 p. 33 in the uniform model `model_crash` of the
variant: one team-free program (`model_crash.Algo`) that, on every instance of at least three
robots, uses at most three colours and meets the goal (the correct robots never collide, stop,
and from then on see each other, every robot an obstacle, for every crash witness of budget 1).
The row `obligation_Aljohani2018Faults_crash_0` follows from it (task #1717).

**The witness is our own repaired program** `ProgramTwo.alProgramTwo` (task #6921), after
Algorithms 1-3 of the paper (pp. 37-43), not the printed algorithm: the printed rule, read
literally, does not stop (`ProgramTwo.lean`).  The theorem is the existence claim of Theorem 1.1;
it says nothing about the correctness of the printed algorithm.

| source | Lean | status |
|---|---|---|
| Theorem 1.1 p. 33, existence of a three-colour solver, N ≥ 3, in `model_crash` | `crash_solver_exists` | PROVED (own program) |
| the printed Algorithms 1-3 (pp. 37-43) as a solver | — | NOT STATED (refuted as printed) |

The model is weaker than the source in two points, recorded at `model_crash`: a robot crashes only
at a round boundary, and collisions are read over the correct robots only.
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Solver

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models

/-- **A crash-tolerant three-colour solver** ([Aljohani2018Faults] Theorem 1.1 p. 33): one uniform
program that uses at most three colours and meets the goal of `model_crash` on every instance with
at least three robots.  The witness is our own repaired program `ProgramTwo.alProgramTwo` (task
#6921), not the printed one; its analysis is `Solves.alTwo_obligations` (task #2994). -/
theorem crash_solver_exists :
    ∃ u : model_crash.Algo, ∀ w : model_crash.World, 3 ≤ model_crash.team w →
      model_crash.coloursAt u w ≤ 3 ∧ model_crash.Solves u w :=
  ProgramTwo.crash_solver_of_obligations Solves.alTwo_obligations

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Solver
