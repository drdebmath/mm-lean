module

public import MobilityMatters.Survey.EvacuationDiskSector.Plan
public import MobilityMatters.Survey.EvacuationDiskThreeSector.Motion

@[expose] public section

/-!
Kinematic constraints for the existing sector protocol with any positive team
size. Generic metric and norm helpers are reused from `ThreeSector.Motion`.
This file is independent of the sector geometry and communication arguments.
-/
namespace MobilityMatters.Survey.EvacuationDisk.Sector

open MobilityMatters.Search

namespace Motion

variable {k : ℕ}

theorem sector_pos (hk : 0 < k) : 0 < sector k := by
  unfold sector
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hk)

theorem one_le_scanEnd (hk : 0 < k) : 1 ≤ scanEnd k := by
  unfold scanEnd
  linarith [sector_pos hk]

theorem scanEnd_lt_meetingTime (k : ℕ) : scanEnd k < meetingTime k := by
  unfold scanEnd meetingTime
  linarith

theorem one_lt_meetingTime (hk : 0 < k) : 1 < meetingTime k :=
  lt_of_le_of_lt (one_le_scanEnd hk) (scanEnd_lt_meetingTime k)

theorem meetingTime_nonneg (hk : 0 < k) : 0 ≤ meetingTime k := by
  linarith [one_lt_meetingTime hk]

theorem meetingTime_sub_scanEnd (k : ℕ) : meetingTime k - scanEnd k = 1 := by
  unfold meetingTime scanEnd
  ring

theorem radial_speed (i : Fin k) :
    SpeedBounded 1 (fun t : ℝ => t • start i) := by
  intro s t _hs hst
  change dist (s • circlePoint (angle i)) (t • circlePoint (angle i)) ≤ 1 * (t - s)
  rw [one_mul, ThreeSector.Motion.dist_smul_unit
    (ThreeSector.Motion.norm_circlePoint (angle i)),
    abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith

theorem arc_speed (i : Fin k) :
    SpeedBounded 1 (fun t : ℝ => circlePoint (angle i + (t - 1))) := by
  intro s t _hs hst
  have h := dist_circlePoint_le (angle i + (s - 1)) (angle i + (t - 1))
  have hd : (angle i + (s - 1)) - (angle i + (t - 1)) = s - t := by ring
  rw [hd, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  simpa only [neg_sub, one_mul] using h

theorem return_speed (i : Fin k) :
    SpeedBounded 1 (fun t : ℝ => (meetingTime k - t) • finish i) := by
  intro s t _hs hst
  change dist ((meetingTime k - s) • circlePoint (angle i + sector k))
    ((meetingTime k - t) • circlePoint (angle i + sector k)) ≤ 1 * (t - s)
  rw [one_mul, ThreeSector.Motion.dist_smul_unit
    (ThreeSector.Motion.norm_circlePoint (angle i + sector k))]
  have hd : (meetingTime k - s) - (meetingTime k - t) = t - s := by ring
  rw [hd, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- The capped final trip has unit speed, regardless of its starting time. -/
theorem exit_speed (k : ℕ) (w : OneExit) :
    SpeedBounded 1 (fun t : ℝ => min (t - meetingTime k) 1 • w.exit.pos) := by
  intro s t _hs hst
  rw [one_mul, ThreeSector.Motion.dist_smul_unit (ThreeSector.Motion.norm_exit w)]
  by_cases ht : t - meetingTime k ≤ 1
  · have hs : s - meetingTime k ≤ 1 := by linarith
    rw [min_eq_left hs, min_eq_left ht]
    have hd : (s - meetingTime k) - (t - meetingTime k) = s - t := by ring
    rw [hd, abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith
  · have ht' : 1 ≤ t - meetingTime k := by linarith
    rw [min_eq_right ht']
    by_cases hs : s - meetingTime k ≤ 1
    · rw [min_eq_left hs, abs_of_nonpos (by linarith : s - meetingTime k - 1 ≤ 0)]
      linarith
    · have hs' : 1 ≤ s - meetingTime k := by linarith
      rw [min_eq_right hs', sub_self, abs_zero]
      exact sub_nonneg.mpr hst

theorem baseline_at_meeting (hk : 0 < k) (i : Fin k) :
    baseline i (meetingTime k) = 0 := by
  have hfirst : ¬ meetingTime k ≤ 1 := not_le.mpr (one_lt_meetingTime hk)
  have hscan : ¬ meetingTime k ≤ scanEnd k := not_le.mpr (scanEnd_lt_meetingTime k)
  simp [baseline, hfirst, hscan]

/-- Glue the radial, arc, return and resting phases at their common endpoints. -/
theorem baseline_speedBounded (hk : 0 < k) (i : Fin k) :
    SpeedBounded 1 (baseline i) := by
  let back : ℝ → Point := fun t =>
    if t ≤ meetingTime k then (meetingTime k - t) • finish i else 0
  have hback : SpeedBounded 1 back := by
    apply ThreeSector.Motion.speedBounded_concat (meetingTime_nonneg hk)
      (return_speed i) ThreeSector.Motion.rest_speed
    simp only [sub_self, zero_smul]
  have hscan : SpeedBounded 1 (fun t : ℝ =>
      if t ≤ scanEnd k then circlePoint (angle i + (t - 1)) else back t) := by
    apply ThreeSector.Motion.speedBounded_concat (by linarith [one_le_scanEnd hk])
      (arc_speed i) hback
    dsimp only [back]
    rw [ite_eq_left (le_of_lt (scanEnd_lt_meetingTime k))]
    have hangle : angle i + (scanEnd k - 1) = angle i + sector k := by
      unfold scanEnd
      ring
    simp only [hangle, meetingTime_sub_scanEnd k, one_smul, finish]
  change SpeedBounded 1 (fun t : ℝ =>
    if t ≤ 1 then t • start i
    else if t ≤ scanEnd k then circlePoint (angle i + (t - 1)) else back t)
  apply ThreeSector.Motion.speedBounded_concat (by norm_num) (radial_speed i) hscan
  simp only [ite_eq_left (one_le_scanEnd hk), sub_self, add_zero, one_smul, start]

theorem norm_baseline_le (i : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    ‖baseline i t‖ ≤ 1 := by
  by_cases hfirst : t ≤ 1
  · rw [baseline, ite_eq_left hfirst, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    rw [show ‖start i‖ = 1 from ThreeSector.Motion.norm_circlePoint (angle i), mul_one]
    exact hfirst
  · by_cases hscan : t ≤ scanEnd k
    · rw [baseline, ite_eq_right hfirst, ite_eq_left hscan]
      exact (ThreeSector.Motion.norm_circlePoint (angle i + (t - 1))).le
    · by_cases hmeeting : t ≤ meetingTime k
      · rw [baseline, ite_eq_right hfirst, ite_eq_right hscan, ite_eq_left hmeeting, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmeeting)]
        rw [show ‖finish i‖ = 1 from
          ThreeSector.Motion.norm_circlePoint (angle i + sector k), mul_one]
        linarith [meetingTime_sub_scanEnd k]
      · simpa only [baseline, ite_eq_right hfirst, ite_eq_right hscan, ite_eq_right hmeeting, norm_zero]
          using (zero_le_one : (0 : ℝ) ≤ 1)

end Motion

/-- All phases and phase crossings respect the unit-speed bound. -/
theorem path_speedBounded {k : ℕ} (hk : 0 < k) (w : OneExit) (i : Fin k) :
    SpeedBounded 1 (path w i) := by
  unfold path
  apply ThreeSector.Motion.speedBounded_concat (Motion.meetingTime_nonneg hk)
    (Motion.baseline_speedBounded hk i) (Motion.exit_speed k w)
  simp only [Motion.baseline_at_meeting hk i, sub_self,
    min_eq_left (by norm_num : (0 : ℝ) ≤ 1), zero_smul]

theorem norm_path_le {k : ℕ} (_hk : 0 < k) (w : OneExit) (i : Fin k)
    {t : ℝ} (ht : 0 ≤ t) : ‖path w i t‖ ≤ 1 := by
  by_cases hmeeting : t ≤ meetingTime k
  · simpa only [path, ite_eq_left hmeeting] using Motion.norm_baseline_le i ht
  · rw [path, ite_eq_right hmeeting, norm_smul, Real.norm_eq_abs]
    have hcoeff : 0 ≤ min (t - meetingTime k) 1 :=
      le_min (by linarith) (by norm_num)
    rw [abs_of_nonneg hcoeff, ThreeSector.Motion.norm_exit w, mul_one]
    exact min_le_right _ _

/-- Disk containment is required only at nonnegative physical times. -/
theorem path_mem_unitDisk {k : ℕ} (hk : 0 < k) (w : OneExit) (i : Fin k)
    {t : ℝ} (ht : 0 ≤ t) : path w i t ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
  exact norm_path_le hk w i ht

end MobilityMatters.Survey.EvacuationDisk.Sector
