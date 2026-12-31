module

public import MobilityMatters.Survey.HybridMaintenance.Models.LineManyNoDirection

@[expose] public section

/-!
# hybrid-maintenance / line_many_no_direction: the audited row (hub task #6089)

The survey row `obligation_optimal_time_line_many_no_direction` over the hand-written model
`model_line_many_no_direction` (`Survey/HybridMaintenance/Models/LineManyNoDirection.lean`, hub
task #824; source contract: audit #867).

Source: [Nokhanji2023Dynamic] (Nokhanji, Flocchini, Santoro, IJNC 13(1):18-47, 2023), Theorem 1,
p. 22: "There exists no deterministic algorithm that solves the Dynamic Line Maintenance problem
for all r > 1, regardless of the initial position of the robots and of the location of the faulty
tiles. This results holds even in FSYNC with f = 1."

## Where the proof is

The symmetry argument is proved in the model file (`LineManyNoDirection.sym_run`, `carry_centre`,
`wStar_unsolvable`), by task #824. This file adds no new argument: it states the row under its
tracker name and collects the witnesses that the row is not vacuous. On three tiles with the
centre one faulty and two robots on the end tiles, the second turned by 180°, the FSYNC run stays
symmetric. A robot that lifts the centre tile stands on the centre node together with the other
robot, which is a collision.

The file `Formalization/Bound/HybridMaintenance/LineManyNoDirection.lean` named in the brief is not
generated yet. The row is therefore stated as the claim applied to the model and its assumptions
theorem, which is the text the generator gives to
`Claims.hybrid_maintenance.obligation_optimal_time_line_many_no_direction_at_model`.

## Status table

| source | Lean name | status |
|---|---|---|
| [Nokhanji2023Dynamic] Theorem 1, p. 22 (survey optimality row, `time` impossible) | `obligation_optimal_time_line_many_no_direction_at_model` | PROVED |
| same, for all `r > 1` (audit #867, R1; the generator states no row) | `Models.model_line_many_no_direction_questionOn_two` (model file) | PROVED |
| non-vacuity: every algorithm admits an instance with two robots | `every_algorithm_admits_two_robots` | PROVED |
| non-vacuity: some algorithm solves an admitted instance | `some_algorithm_solves` | PROVED |

## Declared deviations

* The row reads "no algorithm solves every admitted instance", with teams `1 ≤ r ≤ n`; the paper
  says "for all r > 1". The restriction to `r > 1` is the second line of the table.
* The hard instance is formalised for `n = 3`, `r = 2` only, not for every odd `n`; one instance
  is enough for Theorem 1.
* The frames of the model include reflections (no common chirality). The hard instance uses only
  the turn by 180°, so the result does not depend on them.
* The solver of `some_algorithm_solves` is the robot that never acts, on one tile without faults.
  It shows only that the goal can be met in the model.
-/

namespace MobilityMatters.Survey.HybridMaintenance.RowsLineManyNoDirection

open MobilityMatters.Formalization
open MobilityMatters.Survey.HybridMaintenance.Models

/-- **Survey optimality row** ([Nokhanji2023Dynamic], Theorem 1, p. 22): without a common direction
no algorithm maintains the line in every admitted instance, whatever its time. -/
theorem obligation_optimal_time_line_many_no_direction_at_model :
    Claims.hybrid_maintenance.obligation_optimal_time_line_many_no_direction
      (M := model_line_many_no_direction)
      (hassumptions := model_line_many_no_direction_assumptions) :=
  model_line_many_no_direction_optimal_time

/-- Every algorithm admits an instance with at least two robots, so the row excludes no algorithm
through the guard of `Claim`. -/
theorem every_algorithm_admits_two_robots (alg : model_line_many_no_direction.Algo) :
    ∃ w, model_line_many_no_direction.admits alg w ∧ 2 ≤ model_line_many_no_direction.team w :=
  ⟨LineManyNoDirection.wStar, LineManyNoDirection.wStar_admitted alg, le_rfl⟩

/-- The goal of the model can be met: some algorithm solves an instance that it admits. -/
theorem some_algorithm_solves :
    ∃ alg w, model_line_many_no_direction.admits alg w ∧
      model_line_many_no_direction.Solves alg w :=
  ⟨LineManyNoDirection.idle, LineManyNoDirection.w0, LineManyNoDirection.w0_admitted,
    LineManyNoDirection.idle_solves_w0⟩

end MobilityMatters.Survey.HybridMaintenance.RowsLineManyNoDirection
