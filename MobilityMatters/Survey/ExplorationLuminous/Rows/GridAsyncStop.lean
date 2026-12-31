module

public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridAsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopThree
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.GridAsyncStop

@[expose] public section

/-!
# Exploration by luminous robots, variant `grid_async_stop`: the rows

Grids, ASYNC (read as fair SSYNC rounds, engine finding GR-async), terminating, no chirality,
`φ = 1`, over the generated model `model_grid_async_stop` (audit hub task 242).

## The lower row

[Nagahama2022Grid] Theorem 1 (journal p. 79–80): "In case of φ = 1 and k = 2, no algorithm solves
the terminating exploration of grids in the SSYNC model … regardless of the number of colors and a
common chirality."  The row is the uniform `QuestionOn` (no algorithm of at most two robots meets
the goal on every admitted grid).  Every grid is admitted (designated start,
`Designated.meaning.ok = True`), so an algorithm with `agents ≤ 2` that solved every admitted
instance would solve the grid that `GridTwoRobotsAsync.not_task_two` (proved in hub task 1017, a
subtask of hub task 767, on the `11 × 25` grid with a fair alternating SSYNC schedule) gives for it.

Declared deviations the proof relies on (audit 242, `MODEL_NOTES`): the scheduler `async` admits
exactly the fair SSYNC round runs (GR-async), which is the scheduler of Theorem 1; the robots know
`a`, `b` (GR3: Theorem 1's adversary works on each fixed grid) and cannot read their own light in a
tower (GR-self: they are weaker than the source's robots, which only helps an impossibility).
Non-vacuity (audit 242, sanity S1, argued, not machine-checked): one robot that stays meets the goal
on the `1 × 1` grid.

## The upper row: FALSE AT MODEL (hub task 1166)

`obligation_Nagahama2022Grid_grid_async_stop_0` (6 robots, 3 colours, §4.3.6, Algorithm 11) is
**refuted at the variant's model**: `GridAsyncStopThree.line_counter` gives, for every program of
at most six robots (one state, any number of colours), a fair SSYNC run on the `172 × 1` grid
from the designated start in which some node is never visited.  The model admits that grid (GR4;
the source asks `m, n ≥ 3`, p. 96), and its robots cannot split a tower (GR-self: the robots on one
node have the same view and the same state, and the adversary activates whole nodes; the source's
robots read their own colour, p. 77, and Algorithm 11 splits the towers `{W, B}` by it, p. 96–98).
On a line a robot steps onto an empty node towards the inside only next to another robot or at an
end, so the robots never cross the middle of a long line.  The row is false at this model for
reasons of the model (GR4 with GR-self), not of the source.  Without the line, three robots would
not do either: `proof/grid-async-three-impossible.md` (refereed 22 Oct 2026, not formalised) shows
that no three-robot program explores large grids with `φ = 1` and no chirality under SSYNC.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Nagahama2022Grid] Theorem 1, p. 79–80 (two robots, `φ = 1`, SSYNC) | `GridTwoRobotsAsync.not_task_two` | PROVED (hub task 1017) |
| survey row `obligation_lb_Nagahama2022Grid_grid_async_stop_0` (agents ≥ 3) over `model_grid_async_stop` | `obligation_lb_Nagahama2022Grid_grid_async_stop_0` | PROVED (GR-async: fair SSYNC rounds, the scheduler of Theorem 1) |
| (engine) every program of `≤ 6` robots fails on the `172 × 1` grid (fair SSYNC) | `GridAsyncStopThree.line_counter` | PROVED (hub task 1166) |
| the same, in the model of this variant | `not_task_line` | PROVED |
| survey row `obligation_Nagahama2022Grid_grid_async_stop_0` (6 robots, 3 colours, §4.3.6) | `not_obligation_Nagahama2022Grid_grid_async_stop_0_at_model` | FALSE AT MODEL (GR4 with GR-self; not a statement about the source) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStop

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo MobilityMatters.Common
open MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync

/-- **[Nagahama2022Grid], Theorem 1**: at least three robots, on the generated row over the
generated model `model_grid_async_stop`, from `GridTwoRobotsAsync.not_task_two` (hub task 1017). -/
theorem obligation_lb_Nagahama2022Grid_grid_async_stop_0 :
    Claims.exploration_luminous.obligation_lb_Nagahama2022Grid_grid_async_stop_0
      model_grid_async_stop model_grid_async_stop_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : alg.1.team ≤ 2 := ha ⟨1, 1, le_rfl, le_rfl, fun _ _ => (0, 0)⟩
  obtain ⟨w, hw⟩ := GridTwoRobotsAsync.not_task_two alg.1 alg.2 hk
  exact hw (hall w (And.intro trivial trivial) trivial)

/-- No admissible program of at most six robots meets the terminating goal on the `172 × 1`
grid, in the model of the variant `grid_async_stop` (`GridAsyncStopThree.line_counter`). -/
theorem not_task_line (alg : EgoAlgorithm) (hK : alg.states = 1) (hk : alg.team ≤ 6) :
    ¬ Assumptions.Model.Topology.GridEgo.task Models.parts_grid_async_stop alg
      GridAsyncStopThree.lineW := by
  intro hT
  rcases Nat.eq_zero_or_pos alg.program.robots with h0 | hk1
  · let e : EgoProgram.Run alg.program GridAsyncStopThree.lineW.a GridAsyncStopThree.lineW.b 1 :=
      { conf := fun _ => Assumptions.Model.Topology.GridEgo.startConfig
          Assumptions.Engine.Start.Designated.meaning alg.program GridAsyncStopThree.lineW 1
        sched := fun _ => ∅
        adv := fun _ _ => idF }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ i => absurd i.isLt (by omega)
    have hg := hT e rfl ⟨fun _ _ h => h.elim, trivial, hfol, trivial, trivial, trivial⟩
      ⟨fun a _ => absurd a.isLt (by omega), fun _ => ?_⟩
    · obtain ⟨t, r, -⟩ := hg.1 ((⟨0, by decide⟩ : Fin 172), (⟨0, by decide⟩ : Fin 1))
      exact absurd r.isLt (by omega)
    · refine ⟨⟨e.conf 0, fun _ => .idle, fun _ _ => idF⟩, fun i => absurd i.isLt (by omega),
        fun t => ?_⟩
      have : MobilityMatters.Common.Async.roundStart (ι := Fin alg.program.robots) t = 0 := by
        simp [MobilityMatters.Common.Async.roundStart, MobilityMatters.Common.Async.roundLength,
          MobilityMatters.Common.Async.N, h0]
      rw [this]
      rfl
  · have : Nonempty (Fin alg.program.robots) := ⟨⟨0, hk1⟩⟩
    obtain ⟨e, he0, -, hfol, hfair, D, hD⟩ :=
      GridAsyncStopThree.line_counter alg.program hK hk1 hk
    have hg := hT e he0 ⟨fun _ _ h => h.elim, trivial, hfol, trivial, trivial, trivial⟩
      ⟨hfair, fun hnf => AsyncRun.of_fair (e.toExecution hnf) hfair⟩
    obtain ⟨t, r, hr⟩ := hg.1 D
    exact hD t r hr

/-- Row `obligation_Nagahama2022Grid_grid_async_stop_0` (6 robots, 3 colours): **refuted** at
the variant's model, on the `172 × 1` grid (`not_task_line`). -/
theorem not_obligation_Nagahama2022Grid_grid_async_stop_0_at_model :
    ¬ Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_0_at_model := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : alg.1.team ≤ 6 := ha ⟨1, 1, le_rfl, le_rfl, fun _ _ => (0, 0)⟩
  exact not_task_line alg.1 ((Assumptions.Family.Memory.Lights.admissible_iff _ _).mp alg.2.1).2 hk
    (hall GridAsyncStopThree.lineW (And.intro trivial trivial))

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStop
