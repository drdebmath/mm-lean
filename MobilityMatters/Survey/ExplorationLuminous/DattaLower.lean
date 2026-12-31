module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.Bridge
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingObliviousAsyncStop

@[expose] public section

/-!
# Oblivious terminating ring exploration with `φ = 1`: the lower bound of [Datta2013Local]

## What the generated rows say

Over `model_ring_oblivious_async_stop` (ring of `n ≥ 2` nodes; oblivious robots: one colour, one
state; visibility one, strong multiplicity, no common chirality, towers allowed; ASYNC, whose runs
include the atomic rounds with any fair activated set and any frame per robot and round; the start
is the **adversary's and towerless**, an algorithm being admitted on an instance exactly when the
instance's placement is injective; the goal: every node visited and the configuration eventually
constant):

* `obligation_lb_Datta2013Local_ring_oblivious_async_stop_0`: for every `n > 1`, no oblivious
  algorithm with at most `n - 1` robots that is admitted on some ring of `n` nodes solves every
  admitted ring of `n` nodes (`QuestionOn` on the class `size = n`);
* `obligation_optimal_agents_ring_oblivious_async_stop`: the same for every `n`;
* `obligation_optimal_colours_ring_oblivious_async_stop`: no oblivious algorithm solves every
  admitted ring (`Question`).

They are [Datta2013Local] Theorem 3.1 (no deterministic exploration protocol for `φ = 1`,
`1 ≤ k < n`, `n > 1`, semi-synchronous scheduler; Corollary 3.2 for ASYNC) with Definition 2.1
(explore from any towerless configuration).

## The argument

* `Abstract.datta_abstract` (subtask): Theorem 3.1 for abstract robots — a rule reads the numbers
  of robots behind, on and ahead of the robot, the scheduler picks the activated robots, their
  orientations and the towerless start.
* `Bridge.bridge` (subtask): an abstract failing run of the rule of an algorithm (its action on the
  canonical view) gives an admitted ring of `n` nodes that the algorithm does not solve.
* Here: the three rows (the colours row with `n = k + 2`).

## History: the row before 13 Nov 2026 was false

Until the repair of 13 Nov 2026 (defect queue item 34) the model let the algorithm **designate**
its start, towers included, and the row was the per-instance statement "every algorithm with
`k < n` robots fails on every ring of `n > 1` nodes".  That statement was false: four robots solved
the ring of five nodes from the designated start `[2, 1, 0, 0, 1]` with the single moving rule "a
robot alone on its node, with a tower of two on one side and an empty node on the other, steps to
the empty node" (this file's earlier version, `stepAway_solves`, proved it for every frame and
every fair schedule).  The start has a tower, so it is outside [Datta2013Local] Definition 2.1, and
it is not admitted by the repaired model.

## Correspondence

| source / row | Lean name | status |
|---|---|---|
| [Datta2013Local] Theorem 3.1 (Lemmas 3.1–3.10), abstract robots | `Abstract.datta_abstract` | PROVED (hub task 13, with subtasks 71–84) |
| [Datta2013Local] Theorem 2.1 (undistinguished configurations) | `FairRuns.exists_fair_run`, `FairRuns.exists_frozen_run` | REPLACED: the replay has a gap (`proof/datta2013-local-notes.md`); a recurrent class with per-robot service gives a fair run whose positions change infinitely often, a freeze leaves a node unvisited (task 71) |
| Lemmas 3.4–3.8, five or more robots | `DenseInLarge.dense_in_large` | PROVED from a repaired argument (`proof/datta2013-dense-in-large.md`); the sketch's defects are recorded there (Lemma 3.6's two-step replay, the parity of the peeled towers, the odd-residual paragraph); they are defects of the argument, not counterexamples to the theorem |
| the algorithm's rule on the canonical view; the abstract runs as runs of the model | `Bridge.ruleOf`, `Bridge.bridge` | PROVED (hub task 14) |
| generated row `obligation_lb_Datta2013Local_ring_oblivious_async_stop_0` | `obligation_lb_Datta2013Local_ring_oblivious_async_stop_0_generated` | PROVED, exactly as generated |
| generated row `obligation_optimal_agents_ring_oblivious_async_stop` | `obligation_optimal_agents_ring_oblivious_async_stop_generated` | PROVED, exactly as generated |
| generated row `obligation_optimal_colours_ring_oblivious_async_stop` | `obligation_optimal_colours_ring_oblivious_async_stop_generated` | PROVED, exactly as generated (with `n = k + 2`) |

**Non-vacuity.**  The class is inhabited and the model is not degenerate:
`Survey/ExplorationLuminous/RingAsyncTowerlessSolver.lean` (`stay_solves`, `solver_at`, `met_at`, `inhabited_below`: the
`n` robots that never move, one per node, solve every admitted ring of `n` nodes).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.DattaLower.Abstract
open MobilityMatters.Survey.ExplorationLuminous.DattaLower.Bridge

/-- **No algorithm with fewer robots than nodes solves every admitted ring of `n ≥ 2` nodes**:
the adversary's towerless start and run of `datta_abstract`, carried over by `bridge`. -/
theorem fails_somewhere (n : ℕ) (hn : 2 ≤ n) (alg : model_ring_oblivious_async_stop.Algo)
    (hk : alg.1.program.robots < n) :
    ∃ w : model_ring_oblivious_async_stop.World, model_ring_oblivious_async_stop.admits alg w ∧
      model_ring_oblivious_async_stop.size w = n ∧ ¬ model_ring_oblivious_async_stop.Solves alg w := by
  obtain ⟨pos₀, hinj, r, h0, hfail⟩ := datta_abstract n alg.1.program.robots hn hk (ruleOf alg n)
  exact bridge n hn alg pos₀ hinj r h0 hfail

/-- **The survey's lower bound** (`obligation_lb_Datta2013Local_ring_oblivious_async_stop_0`,
[Datta2013Local] Theorem 3.1), generated model. -/
theorem obligation_lb_Datta2013Local_ring_oblivious_async_stop_0_generated :
    Claims.exploration_luminous.obligation_lb_Datta2013Local_ring_oblivious_async_stop_0
      model_ring_oblivious_async_stop model_ring_oblivious_async_stop_assumptions := by
  intro n hn
  rintro ⟨alg, hagents, -, -, -, ⟨w₀, -, -⟩, hall⟩
  have hk : alg.1.program.robots ≤ n - 1 := hagents w₀
  obtain ⟨w, hadm, hsize, hns⟩ := fails_somewhere n hn alg (by omega)
  exact hns (hall w hadm hsize)

/-- **The survey's optimality on the robots** (`obligation_optimal_agents_ring_oblivious_async_stop`),
generated model: for `n ≥ 2` the lower bound; for `n ≤ 1` there is no ring of `n` nodes. -/
theorem obligation_optimal_agents_ring_oblivious_async_stop_generated :
    Claims.exploration_luminous.obligation_optimal_agents_ring_oblivious_async_stop
      model_ring_oblivious_async_stop model_ring_oblivious_async_stop_assumptions := by
  intro n
  rintro ⟨alg, hagents, -, -, -, ⟨w₀, -, hw₀⟩, hall⟩
  have hn : 2 ≤ n := by
    have := w₀.hn
    have h : w₀.n = n := hw₀
    omega
  have hk : alg.1.program.robots ≤ n - 1 := hagents w₀
  obtain ⟨w, hadm, hsize, hns⟩ := fails_somewhere n hn alg (by omega)
  exact hns (hall w hadm hsize)

/-- **The survey's optimality on the colours** (`obligation_optimal_colours_ring_oblivious_async_stop`),
generated model: an oblivious algorithm with `k` robots fails on some admitted ring of `k + 2`
nodes. -/
theorem obligation_optimal_colours_ring_oblivious_async_stop_generated :
    Claims.exploration_luminous.obligation_optimal_colours_ring_oblivious_async_stop
      model_ring_oblivious_async_stop model_ring_oblivious_async_stop_assumptions := by
  rintro ⟨alg, -, -, -, -, -, hall⟩
  obtain ⟨w, hadm, -, hns⟩ :=
    fails_somewhere (alg.1.program.robots + 2) (by omega) alg (by omega)
  exact hns (hall w hadm)

end MobilityMatters.Survey.ExplorationLuminous.DattaLower
