module

public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Plan
public import MobilityMatters.Survey.EvacuationDiskThreeWireless.Bounds

@[expose] public section

/-! Exact scanning phases and discovery witnesses for Algorithm A3. -/
namespace MobilityMatters.Survey.EvacuationDisk.ThreeWireless

/-- Use the same representative, including its endpoint equation, as A2. -/
theorem angle_spec (w : OneExit) :
    0 ≤ angle w ∧ angle w ≤ 2 * Real.pi ∧ circlePoint (angle w) = w.exit.pos := by
  exact TwoWireless.angle_spec w

theorem offset_nonneg (w : OneExit) : 0 ≤ offset w := by
  by_cases hshort : angle w < y
  · simpa only [offset, if_pos hshort] using (angle_spec w).1
  · by_cases hfront : angle w ≤ qAngle
    · simp only [offset, if_neg hshort, if_pos hfront]
      linarith
    · simp only [offset, if_neg hshort, if_neg hfront]
      linarith [(angle_spec w).2.1]

theorem offset_le_searchEnd (w : OneExit) : offset w ≤ searchEnd := by
  by_cases hshort : angle w < y
  · simp only [offset, if_pos hshort]
    exact le_trans (le_of_lt hshort) y_le_searchEnd
  · by_cases hfront : angle w ≤ qAngle
    · simp only [offset, if_neg hshort, if_pos hfront]
      unfold qAngle at hfront
      unfold searchEnd
      linarith
    · simp only [offset, if_neg hshort, if_neg hfront]
      unfold qAngle at hfront
      unfold searchEnd
      linarith

theorem one_le_discoveryTime (w : OneExit) : 1 ≤ discoveryTime w := by
  unfold discoveryTime
  linarith [offset_nonneg w]

theorem discoveryTime_nonneg (w : OneExit) : 0 ≤ discoveryTime w := by
  linarith [one_le_discoveryTime w]

/-- The radial endpoint is also the first point of the counterclockwise scan. -/
theorem baseline_scan0 (s : ℝ) (hs : 0 ≤ s) :
    baseline 0 (1 + s) = circlePoint (y + s) := by
  change base0 (1 + s) = circlePoint (y + s)
  by_cases hfirst : 1 + s ≤ 1
  · have hz : s = 0 := by linarith
    subst s
    simp [base0]
  · rw [base0, if_neg hfirst]
    congr 1
    ring

/-- The clockwise scan includes its radial endpoint at `s = 0`. -/
theorem baseline_scan1 (s : ℝ) (hs : 0 ≤ s) :
    baseline 1 (1 + s) = circlePoint (-s) := by
  change base1 (1 + s) = circlePoint (-s)
  by_cases hfirst : 1 + s ≤ 1
  · have hz : s = 0 := by linarith
    subst s
    simp [base1]
  · rw [base1, if_neg hfirst]
    congr 1
    ring

/-- The short scan includes both B and A. -/
theorem baseline_short_scan (s : ℝ) (hs : 0 ≤ s) (hsy : s ≤ y) :
    baseline 2 (1 + s) = circlePoint s := by
  change base2 (1 + s) = circlePoint s
  by_cases hfirst : 1 + s ≤ 1
  · have hz : s = 0 := by linarith
    subst s
    simp [base2]
  · have hscan : 1 + s ≤ 1 + y := by linarith
    rw [base2, if_neg hfirst, if_pos hscan]
    congr 1
    ring

/-- At `s = y` the closed short-scan branch agrees with the return segment. -/
theorem baseline_short_return (s : ℝ) (hys : y ≤ s) (hs : s ≤ y + 1) :
    baseline 2 (1 + s) = (1 + y - s) • circlePoint y := by
  by_cases heq : s = y
  · subst s
    rw [baseline_short_scan y (le_of_lt y_pos) (le_refl y)]
    simp
  · have hfirst : ¬ 1 + s ≤ 1 := by linarith [y_pos]
    have hscan : ¬ 1 + s ≤ 1 + y := by
      intro h
      apply heq
      linarith
    have hreturn : 1 + s ≤ 2 + y := by linarith
    change base2 (1 + s) = (1 + y - s) • circlePoint y
    rw [base2, if_neg hfirst, if_neg hscan, if_pos hreturn]
    rw [show 2 + y - (1 + s) = 1 + y - s by ring]

/-- Up to the end of search the outward radius is at most `alpha ≤ 1/3`,
so the clamp does not change it. The centre endpoint belongs to both phases. -/
theorem baseline_short_outward (s : ℝ) (hs : y + 1 ≤ s)
    (hsEnd : s ≤ searchEnd) :
    baseline 2 (1 + s) = (s - y - 1) • circlePoint qAngle := by
  by_cases heq : s = y + 1
  · subst s
    rw [baseline_short_return (y + 1) (by linarith) (le_refl _)]
    have hleft : (1 + y - (y + 1) : ℝ) = 0 := by ring
    have hright : (y + 1 - y - 1 : ℝ) = 0 := by ring
    simp only [hleft, hright, zero_smul]
  · have hfirst : ¬ 1 + s ≤ 1 := by linarith [y_pos]
    have hscan : ¬ 1 + s ≤ 1 + y := by linarith
    have hreturn : ¬ 1 + s ≤ 2 + y := by
      intro h
      apply heq
      linarith
    have hradius : 1 + s - 2 - y ≤ 1 := by
      have ha := alpha_le_third
      unfold alpha at ha
      linarith
    change base2 (1 + s) = (s - y - 1) • circlePoint qAngle
    rw [base2, if_neg hfirst, if_neg hscan, if_neg hreturn,
      min_eq_left hradius]
    rw [show 1 + s - 2 - y = s - y - 1 by ring]

/-- The selected finder really reaches the exit. In particular, angle `y`
uses robot 0 immediately, while both representatives `0` and `2π` have offset 0. -/
theorem baseline_finder_at_discovery (w : OneExit) :
    baseline (finder w) (discoveryTime w) = w.exit.pos := by
  by_cases hshort : angle w < y
  · simp only [finder, discoveryTime, offset, if_pos hshort]
    rw [baseline_short_scan (angle w) (angle_spec w).1 (le_of_lt hshort)]
    exact (angle_spec w).2.2
  · by_cases hfront : angle w ≤ qAngle
    · simp only [finder, discoveryTime, offset, if_neg hshort, if_pos hfront]
      rw [baseline_scan0 (angle w - y) (by linarith)]
      rw [show y + (angle w - y) = angle w by ring]
      exact (angle_spec w).2.2
    · simp only [finder, discoveryTime, offset, if_neg hshort, if_neg hfront]
      rw [baseline_scan1 (2 * Real.pi - angle w) (by
        linarith [(angle_spec w).2.1])]
      rw [show -(2 * Real.pi - angle w) = angle w - 2 * Real.pi by ring,
        TwoWireless.circlePoint_sub_two_pi]
      exact (angle_spec w).2.2

/-- Discovery is on the baseline branch of the actual path, not merely a
witness for an auxiliary scanning curve. -/
theorem path_discovery (w : OneExit) :
    path w (finder w) (discoveryTime w) = w.exit.pos := by
  rw [path, if_pos (le_refl (discoveryTime w))]
  exact baseline_finder_at_discovery w

/-- After the short scan any discovered exit lies on one of the two continuing
search fronts. The orientation of the equality is convenient for chord costs. -/
theorem offset_fronts_of_y_lt (w : OneExit) (hy : y < offset w) :
    w.exit.pos = circlePoint (y + offset w) ∨
      w.exit.pos = circlePoint (-offset w) := by
  by_cases hshort : angle w < y
  · have hoff : offset w = angle w := by simp only [offset, if_pos hshort]
    rw [hoff] at hy
    linarith
  · by_cases hfront : angle w ≤ qAngle
    · left
      have hoff : offset w = angle w - y := by
        simp only [offset, if_neg hshort, if_pos hfront]
      rw [hoff, show y + (angle w - y) = angle w by ring]
      exact (angle_spec w).2.2.symm
    · right
      have hoff : offset w = 2 * Real.pi - angle w := by
        simp only [offset, if_neg hshort, if_neg hfront]
      rw [hoff, show -(2 * Real.pi - angle w) = angle w - 2 * Real.pi by ring,
        TwoWireless.circlePoint_sub_two_pi]
      exact (angle_spec w).2.2.symm

end MobilityMatters.Survey.EvacuationDisk.ThreeWireless
