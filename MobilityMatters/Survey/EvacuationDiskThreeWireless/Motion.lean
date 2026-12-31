module

public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Plan
public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Bounds

@[expose] public section

/-!
Kinematics of the closed paths of Algorithm A3.  All baseline estimates hold
for every robot and every nonnegative physical time, not just up to discovery.
The only discovery hypothesis needed for physicality is its lower bound `1 ≤ D`.
The actual clamped chord phase reuses the two-wireless motion component.
-/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeWireless

open MobilityMatters.Search

namespace Motion

/-- The radial estimates are independent of the chosen boundary direction. -/
theorem radial_speed (θ : ℝ) :
    SpeedBounded 1 (fun t : ℝ => t • circlePoint θ) := by
  intro s t _hs hst
  rw [one_mul, ThreeSector.Motion.dist_smul_unit
    (ThreeSector.Motion.norm_circlePoint θ),
    abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith

theorem arc_speed (θ : ℝ) :
    SpeedBounded 1 (fun t : ℝ => circlePoint (θ + (t - 1))) := by
  intro s t _hs hst
  have h := dist_circlePoint_le (θ + (s - 1)) (θ + (t - 1))
  have hd : (θ + (s - 1)) - (θ + (t - 1)) = s - t := by ring
  rw [hd, abs_of_nonpos (sub_nonpos.mpr hst)] at h
  simpa only [neg_sub, one_mul] using h

theorem clockwise_arc_speed :
    SpeedBounded 1 (fun t : ℝ => circlePoint (-(t - 1))) := by
  intro s t _hs hst
  have h := dist_circlePoint_le (-(s - 1)) (-(t - 1))
  have hd : -(s - 1) - -(t - 1) = t - s := by ring
  rw [hd, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  simpa only [one_mul] using h

theorem inward_speed (θ a : ℝ) :
    SpeedBounded 1 (fun t : ℝ => (a - t) • circlePoint θ) := by
  intro s t _hs hst
  rw [one_mul, ThreeSector.Motion.dist_smul_unit
    (ThreeSector.Motion.norm_circlePoint θ)]
  have hd : (a - s) - (a - t) = t - s := by ring
  rw [hd, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- The final radial cap is nonexpansive, including times on opposite sides of
its endpoint.  No restriction to the search interval is used. -/
theorem capped_radial_speed (θ a : ℝ) :
    SpeedBounded 1 (fun t : ℝ => min (t - a) 1 • circlePoint θ) := by
  intro s t _hs hst
  rw [one_mul, ThreeSector.Motion.dist_smul_unit
    (ThreeSector.Motion.norm_circlePoint θ)]
  calc
    |min (s - a) 1 - min (t - a) 1| ≤
        max |(s - a) - (t - a)| |(1 : ℝ) - 1| :=
      abs_min_sub_min_le_max _ _ _ _
    _ = t - s := by
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      have hd : (s - a) - (t - a) = s - t := by ring
      rw [hd, abs_of_nonpos (sub_nonpos.mpr hst)]
      ring

theorem base0_speedBounded : SpeedBounded 1 base0 := by
  unfold base0
  apply ThreeSector.Motion.speedBounded_concat (by norm_num)
    (radial_speed y) (arc_speed y)
  simp only [sub_self, add_zero, one_smul]

theorem base1_speedBounded : SpeedBounded 1 base1 := by
  unfold base1
  apply ThreeSector.Motion.speedBounded_concat (by norm_num)
    (radial_speed 0) clockwise_arc_speed
  simp only [sub_self, neg_zero, one_smul]

/-- The third robot's joins are at `1`, `1 + y`, and `2 + y`;
the last cap at `3 + y` is covered by `capped_radial_speed`. -/
theorem base2_speedBounded : SpeedBounded 1 base2 := by
  let back : ℝ → Point := fun t =>
    if t ≤ 2 + y then (2 + y - t) • circlePoint y
    else min (t - 2 - y) 1 • circlePoint qAngle
  have hcap : SpeedBounded 1
      (fun t : ℝ => min (t - 2 - y) 1 • circlePoint qAngle) := by
    simpa only [sub_sub] using capped_radial_speed qAngle (2 + y)
  have hback : SpeedBounded 1 back := by
    apply ThreeSector.Motion.speedBounded_concat (by linarith [y_pos])
      (inward_speed y (2 + y)) hcap
    have hz : (2 + y) - 2 - y = 0 := by ring
    simp only [sub_self, hz, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), zero_smul]
  have hscan : SpeedBounded 1 (fun t : ℝ =>
      if t ≤ 1 + y then circlePoint (t - 1) else back t) := by
    apply ThreeSector.Motion.speedBounded_concat (by linarith [y_pos])
      (by simpa only [zero_add] using arc_speed 0) hback
    dsimp only [back]
    rw [if_pos (by linarith : 1 + y ≤ 2 + y)]
    have ha : 1 + y - 1 = y := by ring
    have hc : 2 + y - (1 + y) = 1 := by ring
    simp only [ha, hc, one_smul]
  change SpeedBounded 1 (fun t : ℝ =>
    if t ≤ 1 then t • circlePoint 0
    else if t ≤ 1 + y then circlePoint (t - 1) else back t)
  apply ThreeSector.Motion.speedBounded_concat (by norm_num) (radial_speed 0) hscan
  rw [if_pos (by linarith [y_pos] : (1 : ℝ) ≤ 1 + y)]
  simp only [sub_self, one_smul]

/-- All three closed baseline functions have actual speed at most one. -/
theorem baseline_speedBounded (i : Fin 3) : SpeedBounded 1 (baseline i) := by
  by_cases h0 : i = 0
  · have he : baseline i = base0 := by funext t; simp only [baseline, if_pos h0]
    rw [he]; exact base0_speedBounded
  · by_cases h1 : i = 1
    · have he : baseline i = base1 := by
        funext t; simp only [baseline, if_neg h0, if_pos h1]
      rw [he]; exact base1_speedBounded
    · have he : baseline i = base2 := by
        funext t; simp only [baseline, if_neg h0, if_neg h1]
      rw [he]; exact base2_speedBounded

@[simp] theorem baseline_origin (i : Fin 3) : baseline i 0 = 0 := by
  simp [baseline, base0, base1, base2]

theorem norm_base0_le {t : ℝ} (ht : 0 ≤ t) : ‖base0 t‖ ≤ 1 := by
  by_cases h : t ≤ 1
  · rw [base0, if_pos h, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      ThreeSector.Motion.norm_circlePoint, mul_one]
    exact h
  · rw [base0, if_neg h]
    exact (ThreeSector.Motion.norm_circlePoint _).le

theorem norm_base1_le {t : ℝ} (ht : 0 ≤ t) : ‖base1 t‖ ≤ 1 := by
  by_cases h : t ≤ 1
  · rw [base1, if_pos h, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      ThreeSector.Motion.norm_circlePoint, mul_one]
    exact h
  · rw [base1, if_neg h]
    exact (ThreeSector.Motion.norm_circlePoint _).le

theorem norm_base2_le {t : ℝ} (ht : 0 ≤ t) : ‖base2 t‖ ≤ 1 := by
  by_cases hfirst : t ≤ 1
  · rw [base2, if_pos hfirst, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      ThreeSector.Motion.norm_circlePoint, mul_one]
    exact hfirst
  · by_cases hscan : t ≤ 1 + y
    · rw [base2, if_neg hfirst, if_pos hscan]
      exact (ThreeSector.Motion.norm_circlePoint _).le
    · by_cases hback : t ≤ 2 + y
      · rw [base2, if_neg hfirst, if_neg hscan, if_pos hback, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hback),
          ThreeSector.Motion.norm_circlePoint, mul_one]
        linarith
      · rw [base2, if_neg hfirst, if_neg hscan, if_neg hback, norm_smul,
          Real.norm_eq_abs]
        have hc : 0 ≤ min (t - 2 - y) 1 :=
          le_min (by linarith) (by norm_num)
        rw [abs_of_nonneg hc, ThreeSector.Motion.norm_circlePoint, mul_one]
        exact min_le_right _ _

theorem norm_baseline_le (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    ‖baseline i t‖ ≤ 1 := by
  by_cases h0 : i = 0
  · simpa only [baseline, if_pos h0] using norm_base0_le ht
  · by_cases h1 : i = 1
    · simpa only [baseline, if_neg h0, if_pos h1] using norm_base1_le ht
    · simpa only [baseline, if_neg h0, if_neg h1] using norm_base2_le ht

end Motion

/-- Baseline disk containment holds for every nonnegative time. -/
theorem baseline_mem_unitDisk (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    baseline i t ∈ unitDisk := by
  rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
  exact Motion.norm_baseline_le i ht

@[simp] theorem path_origin (w : OneExit) (i : Fin 3)
    (hD : 1 ≤ discoveryTime w) : path w i 0 = 0 := by
  have hD0 : 0 ≤ discoveryTime w := by linarith
  simp only [path, if_pos hD0, Motion.baseline_origin]

@[simp] theorem path_at_discovery (w : OneExit) (i : Fin 3) :
    path w i (discoveryTime w) = baseline i (discoveryTime w) := by
  simp only [path, le_refl, ite_true]

/-- Gluing the baseline to actual chord travel proves the speed constraint;
no speed or budget conclusion is a hypothesis. -/
theorem path_speedBounded (w : OneExit) (i : Fin 3)
    (hD : 1 ≤ discoveryTime w) : SpeedBounded 1 (path w i) := by
  unfold path
  apply ThreeSector.Motion.speedBounded_concat (by linarith)
    (Motion.baseline_speedBounded i)
    (TwoWireless.Motion.travel_shift_speedBounded
      (baseline i (discoveryTime w)) w.exit.pos (discoveryTime w))
  simp only [sub_self, TwoWireless.Motion.travel_zero]

theorem path_mem_unitDisk (w : OneExit) (i : Fin 3)
    (hD : 1 ≤ discoveryTime w) {t : ℝ} (ht : 0 ≤ t) :
    path w i t ∈ unitDisk := by
  by_cases h : t ≤ discoveryTime w
  · rw [path, if_pos h]
    exact baseline_mem_unitDisk i ht
  · rw [path, if_neg h]
    exact TwoWireless.Motion.travel_mem_unitDisk
      (baseline_mem_unitDisk i (by linarith))
      (TwoWireless.Motion.exit_mem_unitDisk w) _

/-- Arrival includes a zero-length chord at discovery itself.  This identity
needs no lower bound on discovery, unlike physical-time constraints. -/
theorem path_eq_exit_of_arrival_le (w : OneExit) (i : Fin 3) {t : ℝ}
    (h : discoveryTime w + dist (baseline i (discoveryTime w)) w.exit.pos ≤ t) :
    path w i t = w.exit.pos := by
  by_cases ht : t ≤ discoveryTime w
  · have hn := dist_nonneg (x := baseline i (discoveryTime w)) (y := w.exit.pos)
    have hd0 : dist (baseline i (discoveryTime w)) w.exit.pos = 0 := by linarith
    have htD : t = discoveryTime w := by linarith
    rw [htD, path_at_discovery]
    exact dist_eq_zero.mp hd0
  · rw [path, if_neg ht]
    exact TwoWireless.Motion.travel_eq_end _ _ (by linarith)

end MobilityMatters.Survey.EvacuationDisk.ThreeWireless
