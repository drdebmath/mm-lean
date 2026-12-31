module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Async
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncTriangle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquare
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFive
public import MobilityMatters.Survey.UniformCircleFormation.AsyncMany

@[expose] public section

/-!
# Uniform circle formation, ASYNC: one oblivious program for every team `n ≥ 3`

The core result of hub task #720 (rows of the variant `async`).  [Flocchini2017Uniform]
Thm 6.1 (p.76: Thm 5.3.14 for `n > 5`, Thms 5.4.1 and 5.4.3 for `n = 3, 5`) gives an oblivious
ASYNC algorithm without lights for every `n ≠ 4` from distinct starts, non-rigid, disoriented;
[Mamino2016Square] Thm 8 (p.6) gives one for `n = 4` in the same model.  The two combine into
one uniform program by branching on the number of points in the snapshot, which is sound
because both algorithms are collision-free ([Flocchini2017Uniform] p.59, proof of Lemma 5.3.4:
"no collisions occur because the trajectories are all disjoint"; for Mamino the prover checks it).

**Proof.** `AsyncUniformAssembly.claim_of_local_solvers` replays every event run of the combined program
as a run of the solver for the actual team: that solver keeps the positions distinct on every event
prefix, so each stored Look shows exactly `n` points and selects the rule for `n`. The four local
solvers prove this collision freedom together with the Goal on fair runs.

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform Theorem 6.1 (p. 76) for `n ≠ 4`, with Mamino2016Square Theorem 8 (p. 6) for `n = 4`: one program for every `n ≥ 3` | `async_uniform_solver` | PROVED (existence of a program) |
| Three robots, Flocchini2017Uniform Theorem 5.4.1 | `AsyncTriangle.triangle_solver` | PROVED |
| Four robots, Mamino2016Square Theorem 8 | `AsyncSquare.square_solver` | PROVED (existence of a solver) |
| The cautious moves as printed, Mamino2016Square §4 | none | NOT STATED |
| Five robots, Flocchini2017Uniform Theorem 5.4.3 | `AsyncFive.five_solver` | PROVED |
| More than five robots, Flocchini2017Uniform Theorem 5.3.14 | `AsyncMany.many_solver` | PROVED |

For four robots the rule is our own repaired program, not the printed cautious moves: the paper leaves
their critical points open (see `AsyncSquare`). For more than five robots the rule is Algorithm UCF with
one extra guard, `FinishOverride` (see `AsyncCircleAlgorithm`). The generated model re-chooses each
robot's similarity frame at every Look. The time bound is `finite`: no epoch bound is stated.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncUniformSolver

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- **One program without colours solves uniform circle formation for every team `n ≥ 3`** in the
generated ASYNC model, in finite time. -/
theorem async_uniform_solver :
    ClaimT model_async (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 0)) .finite .finite := by
  apply AsyncUniformAssembly.claim_of_local_solvers
  intro k hk
  by_cases h3 : k = 3
  · subst k
    exact AsyncTriangle.triangle_solver
  by_cases h4 : k = 4
  · subst k
    exact AsyncSquare.square_solver
  by_cases h5 : k = 5
  · subst k
    exact AsyncFive.five_solver
  obtain ⟨target, htarget⟩ := AsyncMany.many_solver
  exact ⟨target, htarget k (by omega)⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncUniformSolver
