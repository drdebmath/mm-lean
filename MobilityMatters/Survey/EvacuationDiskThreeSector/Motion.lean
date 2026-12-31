module

public import MobilityMatters.Survey.EvacuationDiskThreeSector.Plan

@[expose] public section

/-!
Kinematic constraints for the three-sector paths.  Every phase has a concrete
unit-speed estimate; concatenation uses equality at the phase boundaries.
This file does not assert causality or face-to-face communication correctness.
-/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeSector

open MobilityMatters.Search

namespace Motion

/-- The sector angle `sector = 2π/3` is positive (unfold and `positivity`). -/
theorem sector_pos : 0 < sector := by
  unfold sector
  positivity

/-- The scanning phase ends no earlier than time `1`: `1 ≤ scanEnd`, since `scanEnd = 1 + sector` and `sector_pos`. -/
theorem one_le_scanEnd : 1 ≤ scanEnd := by
  unfold scanEnd
  linarith [sector_pos]

/-- The scan ends strictly before the meeting time: `scanEnd < meetingTime`, because `scanEnd = 1 + sector` and `meetingTime = 2 + sector`. -/
theorem scanEnd_lt_meetingTime : scanEnd < meetingTime := by
  unfold scanEnd meetingTime
  linarith

/-- The meeting time is strictly greater than `1`, by chaining `one_le_scanEnd` with `scanEnd_lt_meetingTime`. -/
theorem one_lt_meetingTime : 1 < meetingTime :=
  lt_of_le_of_lt one_le_scanEnd scanEnd_lt_meetingTime

/-- The meeting time is nonnegative, a weakening of `one_lt_meetingTime`; it is the nonnegativity side condition used when gluing phases at `meetingTime`. -/
theorem meetingTime_nonneg : 0 ≤ meetingTime := by
  linarith [one_lt_meetingTime]

/-- The gap from `scanEnd = 1 + sector` to `meetingTime = 2 + sector` is exactly one time unit. No hypothesis is needed: both definitions unfold to expressions differing by `1`. -/
theorem meetingTime_sub_scanEnd : meetingTime - scanEnd = 1 := by
  unfold meetingTime scanEnd
  ring

/-- For `w : OneExit`, the exit position `w.exit.pos` lies on the unit sphere (`w.exit.onBoundary`), so its norm is `1`. -/
theorem norm_exit (w : OneExit) : ‖w.exit.pos‖ = 1 := by
  simpa only [dist_zero_right] using (Metric.mem_sphere.mp w.exit.onBoundary)

/-- The outbound phase `fun t => t • start i` is unit-speed: `start i = circlePoint (angle i)` is a unit vector, so `dist_smul_unit` gives distance `|s - t|` between the values at `s` and `t`, which is at most `t - s` when `s ≤ t`. -/
theorem radial_speed (i : Fin 3) :
    SpeedBounded 1 (fun t : ℝ => t • start i) := by
  intro s t _hs hst
  change dist (s • circlePoint (angle i)) (t • circlePoint (angle i)) ≤ 1 * (t - s)
  rw [one_mul, dist_smul_unit (norm_circlePoint (angle i)),
    abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith

/-- During scanning, robot `i` follows `fun t => circlePoint (angle i + (t - 1))`. The angle changes by `t - s` between times `s` and `t`, and `dist_circlePoint_le` bounds the resulting distance by that angular difference, hence by `t - s` when `s ≤ t`. -/
theorem arc_speed (i : Fin 3) :
    SpeedBounded 1 (fun t : ℝ => circlePoint (angle i + (t - 1))) := by
  intro s t _hs hst
  have h := dist_circlePoint_le (angle i + (s - 1)) (angle i + (t - 1))
  have hd : (angle i + (s - 1)) - (angle i + (t - 1)) = s - t := by ring
  rw [hd, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  simpa only [neg_sub, one_mul] using h

/-- The return phase `fun t => (meetingTime - t) • finish i` moves radially from `finish i = circlePoint (angle i + sector)` toward the origin. Since `finish i` is a unit vector, `dist_smul_unit` gives distance `|t - s|` between the values at `s` and `t`, which is at most `t - s` when `s ≤ t`. -/
theorem return_speed (i : Fin 3) :
    SpeedBounded 1 (fun t : ℝ => (meetingTime - t) • finish i) := by
  intro s t _hs hst
  change dist ((meetingTime - s) • circlePoint (angle i + sector))
    ((meetingTime - t) • circlePoint (angle i + sector)) ≤ 1 * (t - s)
  rw [one_mul, dist_smul_unit (norm_circlePoint (angle i + sector))]
  have hd : (meetingTime - s) - (meetingTime - t) = t - s := by ring
  rw [hd, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- The constant path `fun _ => (0 : Point)` is unit-speed trivially: the distance between its values at any two times is `0`, which is at most `t - s` when `s ≤ t`. -/
theorem rest_speed : SpeedBounded 1 (fun _ : ℝ => (0 : Point)) := by
  intro s t _hs hst
  simpa only [dist_self, one_mul] using sub_nonneg.mpr hst

/-- The cap at one unit of travel introduces no speed discontinuity. -/
theorem exit_speed (w : OneExit) :
    SpeedBounded 1 (fun t : ℝ => min (t - meetingTime) 1 • w.exit.pos) := by
  intro s t _hs hst
  rw [one_mul, dist_smul_unit (norm_exit w)]
  by_cases ht : t - meetingTime ≤ 1
  · have hs : s - meetingTime ≤ 1 := by linarith
    rw [min_eq_left hs, min_eq_left ht]
    have hd : (s - meetingTime) - (t - meetingTime) = s - t := by ring
    rw [hd, abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith
  · have ht' : 1 ≤ t - meetingTime := by linarith
    rw [min_eq_right ht']
    by_cases hs : s - meetingTime ≤ 1
    · rw [min_eq_left hs, abs_of_nonpos (by linarith : s - meetingTime - 1 ≤ 0)]
      linarith
    · have hs' : 1 ≤ s - meetingTime := by linarith
      rw [min_eq_right hs', sub_self, abs_zero]
      exact sub_nonneg.mpr hst

/-- At `meetingTime`, `baseline i` has passed the first two branches (`meetingTime > 1` and `meetingTime > scanEnd`), so it takes the return branch `(meetingTime - meetingTime) • finish i`, which equals `0`. -/
theorem baseline_at_meeting (i : Fin 3) : baseline i meetingTime = 0 := by
  have hfirst : ¬ meetingTime ≤ 1 := not_le.mpr one_lt_meetingTime
  have hscan : ¬ meetingTime ≤ scanEnd := not_le.mpr scanEnd_lt_meetingTime
  simp [baseline, hfirst, hscan]

/-- The three joins are at times `1`, `scanEnd`, and `meetingTime`.
The estimates also cover pairs of times belonging to different phases. -/
theorem baseline_speedBounded (i : Fin 3) : SpeedBounded 1 (baseline i) := by
  let back : ℝ → Point := fun t =>
    if t ≤ meetingTime then (meetingTime - t) • finish i else 0
  have hback : SpeedBounded 1 back := by
    apply speedBounded_concat meetingTime_nonneg (return_speed i) rest_speed
    simp only [sub_self, zero_smul]
  have hscan : SpeedBounded 1 (fun t : ℝ =>
      if t ≤ scanEnd then circlePoint (angle i + (t - 1)) else back t) := by
    apply speedBounded_concat (by linarith [one_le_scanEnd]) (arc_speed i) hback
    dsimp only [back]
    rw [ite_eq_left (le_of_lt scanEnd_lt_meetingTime)]
    have hangle : angle i + (scanEnd - 1) = angle i + sector := by
      unfold scanEnd
      ring
    simp only [hangle, meetingTime_sub_scanEnd, one_smul, finish]
  change SpeedBounded 1 (fun t : ℝ =>
    if t ≤ 1 then t • start i
    else if t ≤ scanEnd then circlePoint (angle i + (t - 1)) else back t)
  apply speedBounded_concat (by norm_num) (radial_speed i) hscan
  simp only [ite_eq_left one_le_scanEnd, sub_self, add_zero, one_smul, start]

/-- For `0 ≤ t`, every phase of `baseline i` stays in the closed unit disk: the radial phase `t • start i` has norm `t ≤ 1`; the scanning phase stays on the unit circle; the return phase `(meetingTime - t) • finish i` has coefficient in `[0, 1]` (using `meetingTime - scanEnd = 1`); and after `meetingTime` the position is `0`. -/
theorem norm_baseline_le (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    ‖baseline i t‖ ≤ 1 := by
  by_cases hfirst : t ≤ 1
  · rw [baseline, ite_eq_left hfirst, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    rw [show ‖start i‖ = 1 from norm_circlePoint (angle i), mul_one]
    exact hfirst
  · by_cases hscan : t ≤ scanEnd
    · rw [baseline, ite_eq_right hfirst, ite_eq_left hscan]
      exact (norm_circlePoint (angle i + (t - 1))).le
    · by_cases hmeeting : t ≤ meetingTime
      · rw [baseline, ite_eq_right hfirst, ite_eq_right hscan, ite_eq_left hmeeting, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmeeting)]
        rw [show ‖finish i‖ = 1 from norm_circlePoint (angle i + sector), mul_one]
        linarith [meetingTime_sub_scanEnd]
      · simpa only [baseline, ite_eq_right hfirst, ite_eq_right hscan, ite_eq_right hmeeting, norm_zero]
          using (zero_le_one : (0 : ℝ) ≤ 1)

end Motion

/-- Each robot starts at the origin, independently of the exit. -/
@[simp] theorem path_origin (w : OneExit) (i : Fin 3) : path w i 0 = 0 := by
  simp [path, Motion.meetingTime_nonneg, baseline]

/-- The outbound, scanning, return, resting, and final evacuation phases all
respect the same unit-speed bound, including every phase crossing. -/
theorem path_speedBounded (w : OneExit) (i : Fin 3) : SpeedBounded 1 (path w i) := by
  unfold path
  apply Motion.speedBounded_concat Motion.meetingTime_nonneg
    (Motion.baseline_speedBounded i) (Motion.exit_speed w)
  simp only [Motion.baseline_at_meeting, sub_self,
    min_eq_left (by norm_num : (0 : ℝ) ≤ 1), zero_smul]

/-- For `0 ≤ t`, `path w i t` stays in the closed unit disk. If `t ≤ meetingTime`, it equals `baseline i t` and `Motion.norm_baseline_le` applies; otherwise it is `min (t - meetingTime) 1 • w.exit.pos`, whose scalar coefficient lies in `[0, 1]` and whose direction `w.exit.pos` is a unit vector by `norm_exit`. -/
theorem norm_path_le (w : OneExit) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    ‖path w i t‖ ≤ 1 := by
  by_cases hmeeting : t ≤ meetingTime
  · simpa only [path, ite_eq_left hmeeting] using Motion.norm_baseline_le i ht
  · rw [path, ite_eq_right hmeeting, norm_smul, Real.norm_eq_abs]
    have hcoeff : 0 ≤ min (t - meetingTime) 1 :=
      le_min (by linarith) (by norm_num)
    rw [abs_of_nonneg hcoeff, Motion.norm_exit w, mul_one]
    exact min_le_right _ _

/-- Disk containment is required only at nonnegative physical times. -/
theorem path_mem_unitDisk (w : OneExit) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    path w i t ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
  exact norm_path_le w i ht

end MobilityMatters.Survey.EvacuationDisk.ThreeSector
