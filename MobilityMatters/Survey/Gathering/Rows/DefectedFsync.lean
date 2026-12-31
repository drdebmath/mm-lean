module

public import MobilityMatters.Survey.Gathering.DefectedFsyncModel

@[expose] public section

/-!
# The rows of the variant `defected_fsync` of the family `gathering` (hub task 7283)

Source: [Kim2023Gathering] (OPODIS 2022, LIPIcs 253:14), Section 3, Algorithm 1 (p. 14:6) and
Theorem 7 (p. 14:7): "In the adversarial (N, N - 2)-defected model (N ≥ 5), Algorithm 1 solves the
gathering problem in three rounds." The program is the source's Algorithm 1
(`DefectedAlgorithm1.algorithm1`), one program for all teams.

| Source | Lean | Status |
|---|---|---|
| Theorem 7, five robots or more, 0 colours, three rounds | `obligation_Kim2023Gathering_defected_fsync_0` | PROVED |
| survey optimality "colours tight, no colours" | `obligation_optimal_colours_defected_fsync` | PROVED (the lower half `0 ≤ coloursAt` is trivial) |
| survey optimality "time", upper half | `obligation_optimal_time_defected_fsync_upper` | PROVED (the same statement as the first row) |
| survey optimality "time", lower half | none | NOT STATED (the survey records no lower bound) |
| the explicit bound of three rounds | `time_le_three` | PROVED |

The rows ask for a time `O(1)`; `time_le_three` gives the source's constant. The time is the least
round bound uniform over all runs, and `timeBounded` holds on every covered instance, so the bound is
not the empty infimum. Frames are re-chosen every round (engine finding D1), so the rows are in a
model with more adversary choices than the source.
-/

namespace MobilityMatters.Survey.Gathering.RowsDefectedFsync

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open DefectedAlgorithm1 (algorithm1 secProgram_algorithm1 three_rounds)

/-- **[Kim2023Gathering] Theorem 7** with its constant: Algorithm 1 has a uniform round bound on
every team of five or more robots, and its time is at most three rounds. -/
theorem time_le_three (w : model_defected_fsync.World) (hw : 5 ≤ model_defected_fsync.team w) :
    model_defected_fsync.timeBounded algorithm1 w ∧ model_defected_fsync.time algorithm1 w ≤ 3 := by
  have h := three_rounds secProgram_algorithm1 hw w.start
  have hb : model_defected_fsync.timeBounded algorithm1 w := ⟨3, h⟩
  exact ⟨hb, (DefectedAdversarialFsync.time_le_iff hb).2 h⟩

/-- **Row `obligation_Kim2023Gathering_defected_fsync_0`** ([Kim2023Gathering] Theorem 7,
p. 14:7). -/
theorem obligation_Kim2023Gathering_defected_fsync_0 :
    Claims.gathering.obligation_Kim2023Gathering_defected_fsync_0 model_defected_fsync
      model_defected_fsync_assumptions :=
  ⟨algorithm1, 0, ⟨DefectedAdversarialFsync.witness,
      DefectedAdversarialFsync.witness_admitted _ algorithm1, Nat.le_refl 5⟩,
    fun _ _ => Nat.le_refl 0, trivial,
    ⟨⟨2, fun w hw => (time_le_three w hw.2).2.trans (by norm_num)⟩,
      fun w hw => (time_le_three w hw.2).1⟩,
    fun w hw pos hrun => ⟨3, three_rounds secProgram_algorithm1 hw.2 w.start pos hrun⟩⟩

/-- **Row `obligation_optimal_colours_defected_fsync`**: colour complexity `0` (the lower half,
`0 ≤ colours`, is trivial). -/
theorem obligation_optimal_colours_defected_fsync :
    Claims.gathering.obligation_optimal_colours_defected_fsync model_defected_fsync
      model_defected_fsync_assumptions := by
  obtain ⟨alg, C, h1, h2, -, -, h5⟩ := obligation_Kim2023Gathering_defected_fsync_0
  exact ⟨⟨alg, C, h1, h2, trivial, trivial, h5⟩, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

/-- **Row `obligation_optimal_time_defected_fsync_upper`**: the upper half of the time row, the same
proposition as the first row. -/
theorem obligation_optimal_time_defected_fsync_upper :
    Claims.gathering.obligation_optimal_time_defected_fsync_upper model_defected_fsync
      model_defected_fsync_assumptions :=
  obligation_Kim2023Gathering_defected_fsync_0

end MobilityMatters.Survey.Gathering.RowsDefectedFsync
