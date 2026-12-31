module

public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Plan

@[expose] public section

/-!
Kinematics of the concrete opposite-direction searches and clamped chord travel.
The only geometric hypothesis on discovery used for physical-time constraints is
`1 ≤ discoveryTime w`.  No speed estimate is assumed.  Causality and the sharp
worst-case bound belong to the geometry/strategy layer, not this file.
-/
namespace MobilityMatters.Survey.EvacuationDisk.TwoWireless

open MobilityMatters.Search

namespace Motion

theorem exit_mem_unitDisk (w : OneExit) : w.exit.pos ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
  exact (ThreeSector.Motion.norm_exit w).le

end Motion

/-- This layer leaves the discovery geometry to its caller. -/
@[simp] theorem path_origin (w : OneExit) (i : Fin 2)
    (hD : 1 ≤ discoveryTime w) : path w i 0 = 0 := by
  have hD0 : 0 ≤ discoveryTime w := by linarith
  simp only [path, ite_eq_left hD0, Motion.baseline_origin]

@[simp] theorem path_at_discovery (w : OneExit) (i : Fin 2) :
    path w i (discoveryTime w) = baseline i (discoveryTime w) := by
  simp only [path, le_refl, ite_true]

/-- The second join uses actual chord motion with its proved translated speed
estimate.  In particular there is no speed hypothesis on the evacuation phase. -/
theorem path_speedBounded (w : OneExit) (i : Fin 2)
    (hD : 1 ≤ discoveryTime w) : SpeedBounded 1 (path w i) := by
  unfold path
  apply ThreeSector.Motion.speedBounded_concat (by linarith)
    (Motion.baseline_speedBounded i)
    (Motion.travel_shift_speedBounded (baseline i (discoveryTime w))
      w.exit.pos (discoveryTime w))
  simp only [sub_self, Motion.travel_zero]

theorem path_mem_unitDisk (w : OneExit) (i : Fin 2)
    (hD : 1 ≤ discoveryTime w) {t : ℝ} (ht : 0 ≤ t) :
    path w i t ∈ unitDisk := by
  by_cases h : t ≤ discoveryTime w
  · rw [path, ite_eq_left h]
    exact Motion.baseline_mem_unitDisk i ht
  · rw [path, ite_eq_right h]
    exact Motion.travel_mem_unitDisk
      (Motion.baseline_mem_unitDisk i (by linarith)) (Motion.exit_mem_unitDisk w) _

theorem norm_path_le (w : OneExit) (i : Fin 2)
    (hD : 1 ≤ discoveryTime w) {t : ℝ} (ht : 0 ≤ t) :
    ‖path w i t‖ ≤ 1 := by
  simpa only [unitDisk, Metric.mem_closedBall, dist_zero_right] using
    path_mem_unitDisk w i hD ht

/-- Arrival and all later times, including `t = D` when the chord has length
zero.  This identity itself does not need a nonnegative discovery time. -/
theorem path_eq_exit_of_arrival_le (w : OneExit) (i : Fin 2) {t : ℝ}
    (ht : discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤ t) :
    path w i t = w.exit.pos := by
  by_cases h : t ≤ discoveryTime w
  · have hd0 : dist (baseline i (discoveryTime w)) w.exit.pos = 0 := by
      have hn := dist_nonneg (x := baseline i (discoveryTime w)) (y := w.exit.pos)
      linarith
    have htD : t = discoveryTime w := by
      have hn := dist_nonneg (x := baseline i (discoveryTime w)) (y := w.exit.pos)
      linarith
    rw [htD, path_at_discovery]
    exact dist_eq_zero.mp hd0
  · rw [path, ite_eq_right h]
    exact Motion.travel_eq_end _ _ (by linarith)

theorem path_at_arrival (w : OneExit) (i : Fin 2) :
    path w i (discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos) =
      w.exit.pos :=
  path_eq_exit_of_arrival_le w i le_rfl

/-- Once the scheduled arrival has occurred, the robot stays at the exit. -/
theorem path_permanent_after_arrival (w : OneExit) (i : Fin 2) {t : ℝ}
    (ht : discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤ t) :
    ∀ s, t ≤ s → path w i s = w.exit.pos := by
  intro s hs
  exact path_eq_exit_of_arrival_le w i (ht.trans hs)

/-- A concrete end-goal consequence of the actual movements (a coarse bound,
not the sharp headline bound): every robot reaches the exit by `D + 2`.
The geometry layer can replace the diameter estimate with the sharp chord bound. -/
theorem path_goalAll_coarse (w : OneExit) (hD : 1 ≤ discoveryTime w) :
    GoalAll path OneExit.exits (discoveryTime w + 2) w := by
  intro i
  have hp := Motion.norm_baseline_le i (show 0 ≤ discoveryTime w by linarith)
  have hq := ThreeSector.Motion.norm_exit w
  have hdist : dist (baseline i (discoveryTime w)) w.exit.pos ≤ 2 := by
    calc
      dist (baseline i (discoveryTime w)) w.exit.pos ≤
          dist (baseline i (discoveryTime w)) 0 + dist 0 w.exit.pos :=
        dist_triangle _ _ _
      _ = ‖baseline i (discoveryTime w)‖ + ‖w.exit.pos‖ := by
        rw [dist_zero_right, dist_zero_left]
      _ ≤ 2 := by linarith
  refine ⟨discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos,
    ?_, ?_, w.exit, by simp [OneExit.exits], path_at_arrival w i⟩
  · have hn := dist_nonneg (x := baseline i (discoveryTime w)) (y := w.exit.pos)
    linarith
  · linarith

theorem path_taskAll (w : OneExit) (hD : 1 ≤ discoveryTime w) :
    TaskAll path OneExit.exits w :=
  (path_goalAll_coarse w hD).taskAll

end MobilityMatters.Survey.EvacuationDisk.TwoWireless
