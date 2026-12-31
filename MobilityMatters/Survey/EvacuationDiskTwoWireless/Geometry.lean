module

public import MobilityMatters.Survey.EvacuationDiskTwoWireless.Plan

@[expose] public section

/-! Geometry and actual discovery witnesses for the opposite-boundary searches. -/
namespace MobilityMatters.Survey.EvacuationDisk.TwoWireless

/-- The bounds and endpoint equation belong to the same chosen angle. -/
theorem angle_spec (w : OneExit) :
    0 ≤ angle w ∧ angle w ≤ 2 * Real.pi ∧ circlePoint (angle w) = w.exit.pos := by
  exact Classical.choose_spec (exists_angle w.exit)

theorem angle_nonneg (w : OneExit) : 0 ≤ angle w :=
  (angle_spec w).1

theorem angle_le_two_pi (w : OneExit) : angle w ≤ 2 * Real.pi :=
  (angle_spec w).2.1

theorem circlePoint_angle (w : OneExit) : circlePoint (angle w) = w.exit.pos :=
  (angle_spec w).2.2

/-- Reflection across the horizontal axis agrees with the angle `2π - a`. -/
theorem circlePoint_two_pi_sub (a : ℝ) :
    circlePoint (2 * Real.pi - a) = circlePoint (-a) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Real.cos_two_pi_sub, Real.sin_two_pi_sub]

/-- In particular the clockwise representative may be negative. -/
theorem circlePoint_sub_two_pi (a : ℝ) :
    circlePoint (a - 2 * Real.pi) = circlePoint a := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]

theorem theta_nonneg (w : OneExit) : 0 ≤ theta w := by
  by_cases h : angle w ≤ Real.pi
  · simpa [theta, h] using angle_nonneg w
  · simp only [theta, ite_eq_right h]
    linarith [angle_le_two_pi w]

theorem theta_le_pi (w : OneExit) : theta w ≤ Real.pi := by
  by_cases h : angle w ≤ Real.pi
  · simp [theta, h]
  · simp only [theta, ite_eq_right h]
    linarith

theorem theta_mem_Icc (w : OneExit) : theta w ∈ Set.Icc 0 Real.pi :=
  ⟨theta_nonneg w, theta_le_pi w⟩

theorem sin_theta_nonneg (w : OneExit) : 0 ≤ Real.sin (theta w) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (theta_nonneg w) (theta_le_pi w)

theorem circlePoint_theta_of_le_pi (w : OneExit) (h : angle w ≤ Real.pi) :
    circlePoint (theta w) = w.exit.pos := by
  simpa [theta, h] using circlePoint_angle w

/-- The second robot reaches the exit clockwise, including when the chosen
angle is `2π` and the discovery time is exactly `1`. -/
theorem circlePoint_neg_theta_of_pi_lt (w : OneExit) (h : Real.pi < angle w) :
    circlePoint (-theta w) = w.exit.pos := by
  rw [theta, ite_eq_right (not_le.mpr h)]
  rw [show -(2 * Real.pi - angle w) = angle w - 2 * Real.pi by ring,
    circlePoint_sub_two_pi, circlePoint_angle]

theorem one_le_discoveryTime (w : OneExit) : 1 ≤ discoveryTime w := by
  unfold discoveryTime
  linarith [theta_nonneg w]

theorem discoveryTime_nonneg (w : OneExit) : 0 ≤ discoveryTime w := by
  linarith [one_le_discoveryTime w]

theorem discoveryTime_le_one_add_pi (w : OneExit) :
    discoveryTime w ≤ 1 + Real.pi := by
  unfold discoveryTime
  linarith [theta_le_pi w]

@[simp] theorem sign_zero : sign (0 : Fin 2) = 1 := by
  norm_num [sign]

@[simp] theorem sign_one : sign (1 : Fin 2) = -1 := by
  norm_num [sign]

@[simp] theorem baseline_zero (i : Fin 2) : baseline i 0 = 0 := by
  simp [baseline]

@[simp] theorem baseline_one (i : Fin 2) : baseline i 1 = startPoint := by
  simp [baseline]

/-- The radial branch at `u = 0` agrees with the start of either boundary arc. -/
theorem baseline_scan (i : Fin 2) {u : ℝ} (hu : 0 ≤ u) :
    baseline i (1 + u) = circlePoint (sign i * u) := by
  by_cases h : 1 + u ≤ 1
  · have hz : u = 0 := by linarith
    subst u
    simp [baseline, startPoint]
  · rw [baseline, ite_eq_right h]
    congr 1
    ring

theorem baseline_discoveryTime (w : OneExit) (i : Fin 2) :
    baseline i (discoveryTime w) = circlePoint (sign i * theta w) := by
  exact baseline_scan i (theta_nonneg w)

theorem baseline_finder_discovery (w : OneExit) :
    baseline (finder w) (discoveryTime w) = w.exit.pos := by
  rw [baseline_discoveryTime]
  by_cases h : angle w ≤ Real.pi
  · simpa [finder, h, theta, sign] using circlePoint_angle w
  · simpa [finder, h, sign] using
      circlePoint_neg_theta_of_pi_lt w (lt_of_not_ge h)

/-- Up to and including discovery the actual trajectories are the baselines. -/
theorem path_eq_baseline (w : OneExit) (i : Fin 2) {t : ℝ}
    (ht : t ≤ discoveryTime w) : path w i t = baseline i t := by
  simp only [path, ite_eq_left ht]

@[simp] theorem path_zero (w : OneExit) (i : Fin 2) : path w i 0 = 0 := by
  rw [path_eq_baseline w i (discoveryTime_nonneg w), baseline_zero]

@[simp] theorem path_one (w : OneExit) (i : Fin 2) : path w i 1 = startPoint := by
  rw [path_eq_baseline w i (one_le_discoveryTime w), baseline_one]

theorem path_discovery (w : OneExit) :
    path w (finder w) (discoveryTime w) = w.exit.pos := by
  rw [path_eq_baseline w (finder w) (le_refl _), baseline_finder_discovery]

/-- This is discovery along the actual path, not just along a hypothetical scan. -/
theorem path_found_by_discoveryTime (w : OneExit) :
    FoundExit path OneExit.exits w (finder w) (discoveryTime w) := by
  exact ⟨discoveryTime w, discoveryTime_nonneg w, le_refl _,
    w.exit, by simp [OneExit.exits], path_discovery w⟩

/-- The chord between the two scanning positions. The interval hypothesis is
what makes `sin a` nonnegative, so no absolute value is needed. -/
theorem dist_circlePoint_neg {a : ℝ} (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) :
    dist (circlePoint a) (circlePoint (-a)) = 2 * Real.sin a := by
  have hs : 0 ≤ 2 * Real.sin a :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi ha0 hapi)
  have hsq : dist (circlePoint a) (circlePoint (-a)) ^ 2 =
      (2 * Real.sin a) ^ 2 := by
    rw [dist_circlePoint_sq, show a - -a = 2 * a by ring, Real.cos_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq a]
  exact (sq_eq_sq₀
    (dist_nonneg (x := circlePoint a) (y := circlePoint (-a))) hs).mp hsq

theorem dist_baselines_discoveryTime (w : OneExit) :
    dist (baseline 0 (discoveryTime w)) (baseline 1 (discoveryTime w)) =
      2 * Real.sin (theta w) := by
  simpa only [baseline_discoveryTime, sign_zero, sign_one, one_mul, neg_one_mul]
    using dist_circlePoint_neg (theta_nonneg w) (theta_le_pi w)

/-- Both robots are at distance at most the opposite-boundary chord from the
exit. This is derived from the geometry, with no cost-bound hypothesis. -/
theorem dist_baseline_discovery_le (w : OneExit) (i : Fin 2) :
    dist (baseline i (discoveryTime w)) w.exit.pos ≤ 2 * Real.sin (theta w) := by
  have hs : 0 ≤ 2 * Real.sin (theta w) :=
    mul_nonneg (by norm_num) (sin_theta_nonneg w)
  have hc := dist_circlePoint_neg (theta_nonneg w) (theta_le_pi w)
  rw [baseline_discoveryTime]
  by_cases h : angle w ≤ Real.pi
  · rw [← circlePoint_theta_of_le_pi w h]
    fin_cases i
    · simpa [sign] using hs
    · simpa [sign, dist_comm] using hc.le
  · rw [← circlePoint_neg_theta_of_pi_lt w (lt_of_not_ge h)]
    fin_cases i
    · simpa [sign] using hc.le
    · simpa [sign] using hs

/-- Folding the exit angle preserves its horizontal coordinate. -/
theorem exit_first_coordinate (w : OneExit) : w.exit.pos 0 = Real.cos (theta w) := by
  by_cases h : angle w ≤ Real.pi
  · have he := congrArg (fun p : Point => p 0) (circlePoint_theta_of_le_pi w h)
    simpa [circlePoint] using he.symm
  · have he := congrArg (fun p : Point => p 0)
      (circlePoint_neg_theta_of_pi_lt w (lt_of_not_ge h))
    simpa [circlePoint] using he.symm

/-- On either searched arc, the horizontal coordinate is `cos(t-1)`. -/
theorem baseline_first_coordinate (i : Fin 2) (s : ℝ) (hs : 1 ≤ s) :
    baseline i s 0 = Real.cos (s - 1) := by
  have hb := baseline_scan i (u := s - 1) (by linarith)
  rw [show 1 + (s - 1) = s by ring] at hb
  rw [hb]
  fin_cases i <;> simp [sign, circlePoint]
  rw [show 1 - s = -(s - 1) by ring, Real.cos_neg]

/-- No earlier exit encounter is hidden by the selected-angle parameter. -/
theorem path_no_hit_before (w : OneExit) (i : Fin 2) (s : ℝ)
    (hs : 0 ≤ s) (hlt : s < discoveryTime w) : path w i s ≠ w.exit.pos := by
  rw [path_eq_baseline w i (le_of_lt hlt)]
  intro hhit
  by_cases hs1 : s < 1
  · have hn := congrArg norm hhit
    rw [baseline, ite_eq_left (le_of_lt hs1), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs, norm_startPoint, mul_one, ThreeSector.Motion.norm_exit w] at hn
    linarith
  · have hsge : 1 ≤ s := le_of_not_gt hs1
    have hcos := congrArg (fun p : Point => p 0) hhit
    rw [baseline_first_coordinate i s hsge, exit_first_coordinate w] at hcos
    have hu : 0 ≤ s - 1 := by linarith
    have hult : s - 1 < theta w := by
      unfold discoveryTime at hlt
      linarith
    have hupi : s - 1 ≤ Real.pi := le_trans (le_of_lt hult) (theta_le_pi w)
    have heq := Real.injOn_cos ⟨hu, hupi⟩ (theta_mem_Icc w) hcos
    linarith

/-- Discovery occurs for the first time at `D`, for the actual execution. -/
theorem path_not_found_before (w : OneExit) (t : ℝ) (ht : t < discoveryTime w)
    (i : Fin 2) : ¬ FoundExit path OneExit.exits w i t := by
  rintro ⟨s, hs0, hst, e, he, hpos⟩
  have heq : e = w.exit := by simpa [OneExit.exits] using he
  subst e
  exact path_no_hit_before w i s hs0 (lt_of_le_of_lt hst ht) hpos

end MobilityMatters.Survey.EvacuationDisk.TwoWireless
