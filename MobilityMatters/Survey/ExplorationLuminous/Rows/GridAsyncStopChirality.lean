module

public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.GridAsyncStopChirality
public import MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopThree
public import MobilityMatters.Formalization.Bound.ExplorationLuminous.GridAsyncStopChirality

@[expose] public section

/-!
# Exploration by luminous robots, variant `grid_async_stop_chirality`: the rows

Grids, ASYNC (read as fair SSYNC rounds, engine finding GR-async), terminating, common chirality,
`φ = 1`, over the generated model `model_grid_async_stop_chirality` (audit hub task 242).

## The lower row

[Nagahama2022Grid] Theorem 1 (journal p. 79–80): "In case of φ = 1 and k = 2, no algorithm solves
the terminating exploration of grids in the SSYNC model.  This holds regardless of the number of
colors and a common chirality."  The row is the uniform `QuestionOn` (no algorithm of at most two
robots meets the goal on every admitted grid).  Every grid is admitted (designated start,
`Designated.meaning.ok = True`).

The adversary run of `GridTwoRobotsAsync` (hub task 1017, stated there over the parts of the
variant `grid_async_stop`, chirality none) uses only the frames `idF` and `frameFor …`, all of
them rotations (`mirror = false`, `frm_oriented` below).  So the same run is admitted under a
common chirality, where the environment asks every frame to be oriented
(`GridEgo.env`, clause `P.chirality.common → (e.adv t i).Oriented`), and `not_task_two_chirality`
applies `GridTwoRobotsAsync.not_task_two_with_chirality` over `parts_grid_async_stop_chirality`,
discharging that clause with `frm_oriented`. The two parts differ only in the chirality.  This matches the source: "regardless of … a common chirality",
and the adversary of the proof only turns frames (p. 79).

Declared deviations the proof relies on (audit 242, `MODEL_NOTES`): the scheduler `async` admits
exactly the fair SSYNC round runs (GR-async), which is the scheduler of Theorem 1; the robots know
`a`, `b` (GR3: Theorem 1's adversary works on each fixed grid) and cannot read their own light in a
tower (GR-self: they are weaker than the source's robots, which only helps an impossibility).

## The upper rows: FALSE AT MODEL (hub task 1166)

`obligation_Nagahama2022Grid_grid_async_stop_chirality_0` (3 robots, 3 colours, §4.3.5,
Algorithm 10) and the upper half of `obligation_optimal_agents_grid_async_stop_chirality` are
**refuted at the variant's model**: `GridAsyncStopThree.line_counter` gives, for every program of
at most six robots (one state, any number of colours), a fair SSYNC run on the `172 × 1` grid from
the designated start, with rotation frames only (identity and half turn, so the common chirality's
clause holds), in which some node is never visited.  The model admits that grid (GR4: every grid
with `a, b ≥ 1`; the source asks `m ≥ 2, n ≥ 3`, p. 95), and its robots cannot split a tower
(GR-self: the robots on one node have the same view and the same state, so under the adversary's
schedule, which activates whole nodes, they act alike; the source's robots read their own colour,
p. 77, and Algorithm 10 splits the towers `{G, W}`, `{W, B}` by it, p. 96).  On a line, a
robot steps onto an empty node towards the inside only next to another robot or at an end, so the
robots never cross the middle of a long line.  So the row is false at this model for reasons
of the model (GR4 with GR-self), not of the source: it is not a counterexample to
[Nagahama2022Grid].  Audit 242's finding that Algorithm 10 cannot be transcribed stands; the
brief's target (a three-robot program without own-light guards for every admitted grid) does not
exist.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Nagahama2022Grid] Theorem 1, p. 79–80 (two robots, `φ = 1`, SSYNC, common chirality) | `not_task_two_chirality` | PROVED (from hub task 1017's run; its frames are rotations) |
| survey row `obligation_lb_Nagahama2022Grid_grid_async_stop_chirality_0` (agents ≥ 3) over `model_grid_async_stop_chirality` | `obligation_lb_Nagahama2022Grid_grid_async_stop_chirality_0` | PROVED (GR-async: fair SSYNC rounds, the scheduler of Theorem 1) |
| (engine) every program of `≤ 6` robots fails on the `172 × 1` grid (fair SSYNC, rotation frames) | `GridAsyncStopThree.line_counter` | PROVED (hub task 1166) |
| the same, in the model of this variant | `not_task_line_chirality` | PROVED |
| survey row `obligation_Nagahama2022Grid_grid_async_stop_chirality_0` (3 robots, 3 colours, §4.3.5) | `not_obligation_Nagahama2022Grid_grid_async_stop_chirality_0_at_model` | FALSE AT MODEL (GR4 with GR-self; not a statement about the source) |
| survey row `obligation_optimal_agents_grid_async_stop_chirality` (agents = 3) | `not_obligation_optimal_agents_grid_async_stop_chirality_at_model` | FALSE AT MODEL (upper half refuted as above; the lower half is the lower row, PROVED) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopChirality

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo MobilityMatters.Common
open MobilityMatters.Survey.ExplorationLuminous.GridTwoRobotsAsync

/-- The frames `frameFor v δ` are rotations. -/
theorem frameFor_oriented (v δ : ℤ × ℤ) : (frameFor v δ).Oriented := by
  unfold frameFor
  split <;> rfl

/-- The adversary's frames of `GridTwoRobotsAsync` are rotations. -/
theorem frm_oriented {c K : ℕ} (p : EgoProgram c K) (w : GridRobotInstance)
    (cfg : Configuration (Sys p w) (Fin K)) (π : Fin p.robots → Fin w.a × Fin w.b)
    (j : Fin p.robots) : (frm p w cfg π j).Oriented := by
  unfold frm
  split
  · split
    · rfl
    · exact frameFor_oriented _ _
  · rfl

/-- **[Nagahama2022Grid], Theorem 1, with a common chirality**: no admissible program of at most
two robots meets the terminating goal on every grid, in the model of the variant
`grid_async_stop_chirality`.  The run is that of `GridTwoRobotsAsync.not_task_two`. -/
theorem not_task_two_chirality (alg : EgoAlgorithm) (hk : alg.team ≤ 2) :
    ∃ w : GridRobotInstance,
      ¬ Assumptions.Model.Topology.GridEgo.task Models.parts_grid_async_stop_chirality alg w := by
  exact not_task_two_with_chirality alg Models.parts_grid_async_stop_chirality.chirality
    (fun cfg π i _ => frm_oriented alg.program gridT cfg π i) hk

/-- **[Nagahama2022Grid], Theorem 1**: at least three robots, on the generated row over the
generated model `model_grid_async_stop_chirality`, from `not_task_two_chirality`. -/
theorem obligation_lb_Nagahama2022Grid_grid_async_stop_chirality_0 :
    Claims.exploration_luminous.obligation_lb_Nagahama2022Grid_grid_async_stop_chirality_0
      model_grid_async_stop_chirality model_grid_async_stop_chirality_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : alg.1.team ≤ 2 := ha ⟨1, 1, le_rfl, le_rfl, fun _ _ => (0, 0)⟩
  obtain ⟨w, hw⟩ := not_task_two_chirality alg.1 hk
  exact hw (hall w (And.intro trivial trivial) trivial)

/-- No admissible program of at most six robots meets the terminating goal on the `172 × 1`
grid, in the model of the variant `grid_async_stop_chirality` (`GridAsyncStopThree.line_counter`). -/
theorem not_task_line_chirality (alg : EgoAlgorithm) (hK : alg.states = 1) (hk : alg.team ≤ 6) :
    ¬ Assumptions.Model.Topology.GridEgo.task Models.parts_grid_async_stop_chirality alg
      GridAsyncStopThree.lineW := by
  intro hT
  rcases Nat.eq_zero_or_pos alg.program.robots with h0 | hk1
  · let e : EgoProgram.Run alg.program GridAsyncStopThree.lineW.a GridAsyncStopThree.lineW.b 1 :=
      { conf := fun _ => Assumptions.Model.Topology.GridEgo.startConfig
          Assumptions.Engine.Start.Designated.meaning alg.program GridAsyncStopThree.lineW 1
        sched := fun _ => ∅
        adv := fun _ _ => idF }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ i => absurd i.isLt (by omega)
    have hg := hT e rfl ⟨fun _ _ _ => rfl, trivial, hfol, trivial, trivial, trivial⟩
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
    obtain ⟨e, he0, hor, hfol, hfair, D, hD⟩ :=
      GridAsyncStopThree.line_counter alg.program hK hk1 hk
    have hg := hT e he0 ⟨fun t i _ => hor t i, trivial, hfol, trivial, trivial, trivial⟩
      ⟨hfair, fun hnf => AsyncRun.of_fair (e.toExecution hnf) hfair⟩
    obtain ⟨t, r, hr⟩ := hg.1 D
    exact hD t r hr

/-- Row `obligation_Nagahama2022Grid_grid_async_stop_chirality_0` (3 robots, 3 colours):
**refuted** at the variant's model, on the `172 × 1` grid (`not_task_line_chirality`). -/
theorem not_obligation_Nagahama2022Grid_grid_async_stop_chirality_0_at_model :
    ¬ Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_async_stop_chirality_0_at_model := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : alg.1.team ≤ 3 := ha ⟨1, 1, le_rfl, le_rfl, fun _ _ => (0, 0)⟩
  exact not_task_line_chirality alg.1
    ((Assumptions.Family.Memory.Lights.admissible_iff _ _).mp alg.2.1).2 (by omega)
    (hall GridAsyncStopThree.lineW (And.intro trivial trivial))

/-- Row `obligation_optimal_agents_grid_async_stop_chirality` (`AgentComplexityIs M 3`):
**refuted** at the variant's model; its upper half fails on the `172 × 1` grid. -/
theorem not_obligation_optimal_agents_grid_async_stop_chirality_at_model :
    ¬ Claims.exploration_luminous.obligation_optimal_agents_grid_async_stop_chirality_at_model := by
  rintro ⟨⟨alg, hk, -, hall⟩, -⟩
  have hk' : alg.1.team ≤ 3 := hk
  exact not_task_line_chirality alg.1
    ((Assumptions.Family.Memory.Lights.admissible_iff _ _).mp alg.2.1).2 (by omega)
    (hall GridAsyncStopThree.lineW (And.intro trivial trivial))

end MobilityMatters.Survey.ExplorationLuminous.RowsGridAsyncStopChirality

